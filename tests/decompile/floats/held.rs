//! Values kept in a temporary while the variable or the memory they came from
//! changes: each has the type its reader reads it at.

use super::*;

/// Two doubles that take each other's value at a loop's end pass through a
/// `double`, so the fraction of the one written first is kept.
///
/// The loop is `t = x + y; x = y; y = t` from 1.5 and 2.5, three times round.
#[test]
fn a_double_parked_at_a_loops_end_keeps_its_fraction() {
    let code = [
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[rip+0xff8]
        0xf2, 0x0f, 0x10, 0x0d, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm1,[rip+0xff8]
        0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
        0x66, 0x0f, 0x28, 0xd0, // ASM: movapd xmm2,xmm0
        0xf2, 0x0f, 0x58, 0xd1, // ASM: addsd xmm2,xmm1
        0x66, 0x0f, 0x28, 0xc1, // ASM: movapd xmm0,xmm1
        0x66, 0x0f, 0x28, 0xca, // ASM: movapd xmm1,xmm2
        0xff, 0xca, // ASM: dec edx
        0x75, 0xec, // ASM: jne 0x140001015
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0xc3, // ASM: ret
    ];
    let data = [1.5f64, 2.5].map(f64::to_le_bytes).concat();
    let text = runs_agree(&program64_with_data(&code, &data), 0x1_4000_1000);
    assert!(text.contains("double var2, var3, var4;"), "{text}");
    let body: Vec<&str> = text.lines().map(str::trim).collect();
    let swap = ["var4 = var3;", "var3 += var2;", "var2 = var4;"];
    assert!(body.windows(3).any(|w| w == swap), "{text}");
}

/// A double a compare read before the loop changed it is compared as a
/// `double`: 1.25 is not above 1.5, though it is above the integer 1.
#[test]
fn a_compared_double_a_loop_replaces_keeps_its_fraction() {
    let code = [
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[rip+0xff8]
        0xf2, 0x0f, 0x10, 0x0d, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm1,[rip+0xff8]
        0xf2, 0x0f, 0x10, 0x1d, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm3,[rip+0xff8]
        0x66, 0x0f, 0x28, 0xd0, // ASM: movapd xmm2,xmm0
        0xf2, 0x0f, 0x58, 0xd1, // ASM: addsd xmm2,xmm1
        0x66, 0x0f, 0x2f, 0xd8, // ASM: comisd xmm3,xmm0
        0x66, 0x0f, 0x28, 0xc2, // ASM: movapd xmm0,xmm2
        0x77, 0xee, // ASM: ja 0x140001018
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0xc3, // ASM: ret
    ];
    let data = [1.5f64, 0.75, 1.25].map(f64::to_le_bytes).concat();
    let text = runs_agree(&program64_with_data(&code, &data), 0x1_4000_1000);
    assert!(text.contains("double var1, var2;"), "{text}");
    assert!(text.contains("while (1.25 > var2)"), "{text}");
}

/// The copy of a register declared an integer that a compare reads is the
/// `double` its bits are.
///
/// A `movq` loads the registers and only the compare reads them. The number of the
/// integer would round, and two doubles one step apart would be equal.
#[test]
fn the_bits_of_a_compared_double_a_loop_replaces_are_not_converted() {
    let text = decompiled(
        &program64(&[
            0xf3, 0x0f, 0x7e, 0x01, // ASM: movq xmm0,[rcx]
            0xf3, 0x0f, 0x7e, 0x0a, // ASM: movq xmm1,[rdx]
            0x48, 0x83, 0xc1, 0x08, // ASM: add rcx,8
            0x66, 0x0f, 0x2f, 0xc1, // ASM: comisd xmm0,xmm1
            0xf3, 0x0f, 0x7e, 0x01, // ASM: movq xmm0,[rcx]
            0x77, 0xf2, // ASM: ja 0x140001008
            0x66, 0x41, 0x0f, 0xd6, 0x00, // ASM: movq [r8],xmm0
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert_eq!(declared(&text, "double"), 1, "{text}");
    assert!(text.contains("= *(double*)"), "{text}");
}

/// Two loads of a `movq` that a compare reads after a store are copied as the
/// `double` each holds, not as the number of its bits.
#[test]
fn the_bits_of_two_loads_a_store_may_change_are_not_converted() {
    let text = decompiled(
        &program64(&[
            0xf3, 0x0f, 0x7e, 0x01, // ASM: movq xmm0,[rcx]
            0xf3, 0x0f, 0x7e, 0x0a, // ASM: movq xmm1,[rdx]
            0x66, 0x0f, 0x2f, 0xc1, // ASM: comisd xmm0,xmm1
            0x4c, 0x89, 0x01, // ASM: mov [rcx],r8
            0x77, 0x03, // ASM: ja 0x140001014
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert_eq!(declared(&text, "double"), 2, "{text}");
    assert!(text.contains("= *(double*)a1;"), "{text}");
    assert!(text.contains("= *(double*)a2;"), "{text}");
}

/// A single an integer register carried to the stack is copied as the `float` it
/// is, four bytes of memory and not the eight of the x87 register.
#[test]
fn a_compared_single_moved_as_an_integer_is_copied_as_a_float() {
    let text = decompiled(
        &program64(&[
            0x8b, 0x01, // ASM: mov eax,[rcx]
            0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],eax
            0xd9, 0x44, 0x24, 0x08, // ASM: fld dword [rsp+8]
            0xdd, 0x02, // ASM: fld qword [rdx]
            0xdf, 0xf1, // ASM: fcomip st0,st1
            0xdd, 0xd8, // ASM: fstp st0
            0x4c, 0x89, 0x01, // ASM: mov [rcx],r8
            0x76, 0x06, // ASM: jbe 0x14000101b
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("= *(float*)a1;"), "{text}");
    assert!(!text.contains("*(double*)a1"), "{text}");
}

/// Two vectors that take each other's value at a loop's end pass through a
/// variable of their own width, not a word of the low half.
#[test]
fn a_vector_parked_at_a_loops_end_keeps_its_upper_half() {
    let code = [
        0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
        0xf3, 0x0f, 0x6f, 0x49, 0x10, // ASM: movdqu xmm1,[rcx+0x10]
        0x66, 0x0f, 0x6f, 0xd0, // ASM: movdqa xmm2,xmm0
        0x66, 0x0f, 0x6f, 0xc1, // ASM: movdqa xmm0,xmm1
        0x66, 0x0f, 0x6f, 0xca, // ASM: movdqa xmm1,xmm2
        0xff, 0xca, // ASM: dec edx
        0x75, 0xf0, // ASM: jne 0x140001009
        0xf3, 0x0f, 0x7f, 0x01, // ASM: movdqu [rcx],xmm0
        0xc3, // ASM: ret
    ];
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("uint128_t var2, var3, var4;"), "{text}");
}

/// The low half of a vector a loop replaces before it is compared is held in a
/// word, for the compare reads 64 bits and the upper half may differ from 0.
#[test]
fn a_compared_low_half_a_loop_replaces_is_held_in_a_word() {
    let text = decompiled(
        &program64(&[
            0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
            0x48, 0x83, 0xc1, 0x10, // ASM: add rcx,0x10
            0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax,xmm0
            0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
            0x48, 0x85, 0xc0, // ASM: test rax,rax
            0x75, 0xee, // ASM: jne 0x140001004
            0xf3, 0x0f, 0x7f, 0x02, // ASM: movdqu [rdx],xmm0
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert_eq!(declared(&text, "uint128_t"), 1, "{text}");
}

/// A `double` global compared before a store that may change it is held in a
/// `double`, as is the loaded one it is compared with.
#[test]
fn a_compared_double_global_a_store_may_change_keeps_its_fraction() {
    let mut p = program64_with_data(
        &[
            0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
            0x66, 0x0f, 0x2f, 0x05, 0xf4, 0x0f, 0x00, 0x00, // ASM: comisd xmm0,[0x140002000]
            0x48, 0x89, 0x11, // ASM: mov [rcx],rdx
            0x76, 0x06, // ASM: jbe 0x140001017
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ],
        &1.5f64.to_le_bytes(),
    );
    p.sections[1].writable = true;
    let text = decompiled(&p, 0x1_4000_1000);
    assert_eq!(declared(&text, "double"), 2, "{text}");
}

/// The sine an x87 compare read before a store changed its argument is held in a
/// `double`.
#[test]
fn a_compared_sine_a_store_may_change_keeps_its_fraction() {
    let text = decompiled(
        &program64(&[
            0xdd, 0x01, // ASM: fld qword [rcx]
            0xd9, 0xfb, // ASM: fsincos
            0xdd, 0xd8, // ASM: fstp st0
            0xdd, 0x02, // ASM: fld qword [rdx]
            0xdf, 0xf1, // ASM: fcomip st0,st1
            0xdd, 0xd8, // ASM: fstp st0
            0x4c, 0x89, 0x01, // ASM: mov [rcx],r8
            0x76, 0x06, // ASM: jbe 0x140001017
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert_eq!(declared(&text, "double"), 2, "{text}");
    assert!(text.contains("= sin(*(double*)a1);"), "{text}");
}

/// The rounded `double` an x87 compare read before a store changed its argument
/// is held as the number, not as its bits.
#[test]
fn a_compared_rounding_a_store_may_change_is_held_as_a_double() {
    let text = decompiled(
        &program64(&[
            0xdd, 0x01, // ASM: fld qword [rcx]
            0xd9, 0xfc, // ASM: frndint
            0xdd, 0x02, // ASM: fld qword [rdx]
            0xdf, 0xf1, // ASM: fcomip st0,st1
            0xdd, 0xd8, // ASM: fstp st0
            0x4c, 0x89, 0x01, // ASM: mov [rcx],r8
            0x76, 0x06, // ASM: jbe 0x140001015
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert_eq!(declared(&text, "double"), 2, "{text}");
    assert!(text.contains("= rint(*(double*)a1);"), "{text}");
}

/// Both vectors a `ptest` read before a store changed one are held whole.
#[test]
fn a_tested_vector_a_store_may_change_keeps_its_upper_half() {
    let text = decompiled(
        &program64(&[
            0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
            0x66, 0x0f, 0x38, 0x17, 0x02, // ASM: ptest xmm0,[rdx]
            0x4c, 0x89, 0x02, // ASM: mov [rdx],r8
            0x74, 0x06, // ASM: je 0x140001014
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert_eq!(declared(&text, "uint128_t"), 2, "{text}");
}

/// A `movq` of a vector to a general register takes its low half, so the text
/// compares 64 bits where the upper half may differ from 0.
#[test]
fn a_vector_moved_to_a_general_register_is_its_low_half() {
    let text = decompiled(
        &program64(&[
            0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
            0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax,xmm0
            0x48, 0x85, 0xc0, // ASM: test rax,rax
            0x74, 0x04, // ASM: je 0x140001012
            0xf3, 0x0f, 0x7f, 0x02, // ASM: movdqu [rdx],xmm0
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("uint64_t"), "{text}");
    for whole in ["(xmm0 == 0", "(xmm0 != 0", "(*(uint128_t*)a1 "] {
        assert!(!text.contains(whole), "{text}");
    }
}

/// A `movd` clears what it does not load, so a `comisd` of its register reads
/// no eight bytes of memory.
#[test]
fn a_compared_double_loaded_from_four_bytes_reads_four() {
    let text = decompiled(
        &program64(&[
            0x66, 0x0f, 0x6e, 0x01, // ASM: movd xmm0,[rcx]
            0x66, 0x0f, 0x2f, 0xc1, // ASM: comisd xmm0,xmm1
            0x4c, 0x89, 0x01, // ASM: mov [rcx],r8
            0x77, 0x03, // ASM: ja 0x140001010
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("*(uint32_t*)a1"), "{text}");
    assert!(!text.contains("*(double*)a1"), "{text}");
}

/// A `comisd` of four bytes loaded from a global or a stack word reads no more
/// than those four, though the bytes after the global are the upper half of 1.0.
#[test]
fn a_compared_double_loaded_from_a_narrow_variable_reads_it_alone() {
    let load_global = [0x66, 0x0f, 0x6e, 0x05, 0xf8, 0x0f, 0x00, 0x00]; // ASM: movd xmm0,[0x140002000]
    let load_word = [0x66, 0x0f, 0x6e, 0x44, 0x24, 0x28]; // ASM: movd xmm0,[rsp+0x28]
    let compare = [
        0x66, 0x0f, 0x57, 0xc9, // ASM: xorpd xmm1,xmm1
        0x66, 0x0f, 0x2f, 0xc1, // ASM: comisd xmm0,xmm1
        0x89, 0x11, // ASM: mov [rcx],edx
        0x77, 0x03, // ASM: ja over the next two
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0xc3, // ASM: ret
    ];
    for load in [&load_global[..], &load_word] {
        let mut p = program64_with_data(
            &[load, &compare].concat(),
            &0x3ff0_0000_0000_0000_u64.to_le_bytes(),
        );
        p.sections[1].writable = true;
        let text = runs_agree(&p, 0x1_4000_1000);
        assert!(!text.contains("(double*)&"), "{text}");
    }
}
