//! Stack arguments read again after the call that took them: the word is the
//! callee's own, and holds what the callee left in it.

use borer_engine::analysis::decompile::decompile_named;
use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::{Analysis, EnumSource, Overlay};
use borer_engine::num::{from_usize, lo8, lo32};
use borer_engine::program::{Arch, BinaryFormat, Program, Symbol, SymbolKind};

use crate::decompiled::{decompiled, program64, runs_agree};
use crate::raw;

/// Returns a 64-bit caller that for an odd `ecx` runs `stores`, calls its
/// callee and runs `reads`, and returns 0 for an even one, before that callee.
///
/// # Arguments
///
/// * `stores` - What it stores for the call, which follows at
///   `0x140001009` and their length.
/// * `reads` - What it reads into `eax` after the call.
/// * `callee` - The callee's code, at `0x140001040`.
fn calls_when_odd(stores: &[u8], reads: &[u8], callee: &[u8]) -> Vec<u8> {
    const RETURN: [u8; 5] = [
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0xf6, 0xc1, 0x01, // ASM: test cl,1
        0x74, 0x00, // ASM: jz past the first ret
    ];
    code.extend_from_slice(stores);
    code.extend([0xe8, lo8(from_usize(0x40 - code.len() - 5)), 0, 0, 0]); // ASM: call 0x140001040
    code.extend_from_slice(reads);
    code.extend(RETURN);
    code[8] = lo8(from_usize(code.len() - 9));
    code.extend([0x31, 0xc0]); // ASM: xor eax,eax
    code.extend(RETURN);
    code.resize(0x40, 0xcc);
    code.extend_from_slice(callee);
    code
}

/// Returns a 64-bit caller that passes 1 as its fifth argument for an odd
/// `ecx` and returns that word after the call, before its callee.
///
/// # Arguments
///
/// * `callee` - The callee's code, at `0x140001040`.
fn returns_its_fifth_argument(callee: &[u8]) -> Vec<u8> {
    calls_when_odd(
        &[
            0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],1
        ],
        &[
            0x8b, 0x44, 0x24, 0x20, // ASM: mov eax,[rsp+0x20]
        ],
        callee,
    )
}

/// Returns a 32-bit caller that pushes 1 for an odd argument and pops that
/// word into `eax` after the call, before its callee.
///
/// # Arguments
///
/// * `callee` - The callee's code, at `0x401020`.
fn pops_its_argument(callee: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0xf6, 0x44, 0x24, 0x04, 0x01, // ASM: test byte [esp+4],1
        0x74, 0x09, // ASM: jz 0x401010
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x58, // ASM: pop eax
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(callee);
    code
}

/// A callee that adds to its fifth argument changes the caller's word, so the
/// caller does not return the 1 it stored.
#[test]
fn a_fifth_argument_its_callee_changes_is_not_read_as_stored() {
    let code = returns_its_fifth_argument(&[
        0x01, 0x4c, 0x24, 0x28, // ASM: add [rsp+0x28],ecx
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
}

/// A callee that changes its second stack word alone leaves the first one
/// known.
#[test]
fn only_the_stack_word_its_callee_changes_is_not_read_as_stored() {
    let code = calls_when_odd(
        &[
            0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],1
            0xc7, 0x44, 0x24, 0x28, 0x02, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x28],2
        ],
        &[
            0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
            0x03, 0x44, 0x24, 0x20, // ASM: add eax,[rsp+0x20]
        ],
        &[
            0x01, 0x4c, 0x24, 0x30, // ASM: add [rsp+0x30],ecx
            0xc3, // ASM: ret
        ],
    );
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001019, 1)"), "{text}");
    assert!(!text.contains("arg_after_call(0x140001019, 0)"), "{text}");
}

/// A store in the upper half of a word reads that half back, not the lower.
#[test]
fn the_upper_half_of_a_changed_argument_is_read_as_that_half() {
    let code = calls_when_odd(
        &[
            0xc7, 0x44, 0x24, 0x20, 0x02, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],2
            0xc7, 0x44, 0x24, 0x24, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x24],1
        ],
        &[
            0x8b, 0x44, 0x24, 0x24, // ASM: mov eax,[rsp+0x24]
        ],
        &[
            0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
            0x01, 0x4c, 0x24, 0x2c, // ASM: add [rsp+0x2c],ecx
            0xc3, // ASM: ret
        ],
    );
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("arg_after_call(0x140001019, 0) >> 32"),
        "{text}"
    );
}

/// The same for a pushed word on a 32-bit target.
#[test]
fn a_pushed_argument_its_callee_changes_is_not_read_as_stored() {
    let code = pops_its_argument(&[
        0xff, 0x44, 0x24, 0x04, // ASM: inc dword [esp+4]
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    assert!(text.contains("arg_after_call(0x401009, 0)"), "{text}");
}

/// A frame pointer reaches the argument as the stack pointer does.
#[test]
fn an_argument_changed_through_a_frame_pointer_is_not_read_as_stored() {
    let code = pops_its_argument(&[
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp,esp
        0xff, 0x45, 0x08, // ASM: inc dword [ebp+8]
        0x5d, // ASM: pop ebp
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    assert!(text.contains("arg_after_call(0x401009, 0)"), "{text}");
}

/// Returns the 64-bit program of `returns_its_fifth_argument` and the functions
/// its arguments are handed on through, declared apart.
///
/// # Arguments
///
/// * `chain` - Their code, the callee first, at `0x140001040`, and each one
///   after it at the next multiple of sixteen.
fn hands_its_arguments_on(chain: &[&[u8]]) -> Program {
    let (mut code, mut ranges) = (Vec::new(), vec![(0x1_4000_1000, 0x1_4000_1026)]);
    for function in chain {
        code.resize(code.len().next_multiple_of(0x10), 0xcc);
        let at = 0x1_4000_1040 + from_usize(code.len());
        ranges.push((at, at + from_usize(function.len())));
        code.extend_from_slice(function);
    }
    let mut p = program64(&returns_its_fifth_argument(&code));
    p.function_ranges = ranges;
    p
}

/// Changes the fifth argument.
const ADDS: [u8; 5] = [
    0x01, 0x4c, 0x24, 0x28, // ASM: add [rsp+0x28],ecx
    0xc3, // ASM: ret
];

/// Jumps on to the function sixteen bytes after it, past work of its own.
const WORKS: [u8; 7] = [
    0xff, 0xc1, // ASM: inc ecx
    0xe9, 0x09, 0x00, 0x00, 0x00, // ASM: jmp the next function
];

/// A callee that jumps on hands its stack words over with it, so the word
/// changes in the function it reaches, past work of its own or none.
#[test]
fn an_argument_changed_past_a_tail_jump_is_not_read_as_stored() {
    let link = [
        0xe9, 0x0b, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
    ];
    for callee in [&WORKS[..], &link[..]] {
        let text = runs_agree(&hands_its_arguments_on(&[callee, &ADDS]), 0x1_4000_1000);
        assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
    }
}

/// A jump taken on a condition hands the words over as well, so the function
/// takes the one its target reads and changes.
#[test]
fn an_argument_changed_past_a_conditional_jump_is_not_read_as_stored() {
    let p = hands_its_arguments_on(&[
        &[
            0x85, 0xd2, // ASM: test edx,edx
            0x74, 0x0c, // ASM: jz 0x140001050
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ],
        &ADDS,
    ]);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
    let text = decompiled(&p, 0x1_4000_1040);
    assert!(text.contains("a5"), "{text}");
}

/// Jumps on a condition do not push out the one every path ends in, nor what
/// that one reaches.
#[test]
fn a_tail_jump_past_conditional_ones_is_followed() {
    for (conditional, last) in [(16_u32, vec![&ADDS[..]]), (15, vec![&WORKS[..], &ADDS])] {
        let first = (6 * conditional + 7).next_multiple_of(0x10);
        let mut jumps = vec![
            0x85, 0xd2, // ASM: test edx,edx
        ];
        for nth in 0..conditional {
            jumps.extend([0x0f, 0x84]); // ASM: jz the target, sixteen bytes after the one before
            jumps.extend((first + 16 * nth - (6 * nth + 8)).to_le_bytes());
        }
        jumps.push(0xe9); // ASM: jmp the function after them
        jumps.extend((first + 16 * conditional - (6 * conditional + 7)).to_le_bytes());
        let mut chain: Vec<&[u8]> = vec![&jumps];
        chain.extend((0..conditional).map(|_| &[0xc3][..])); // ASM: ret
        chain.extend(last);
        let text = runs_agree(&hands_its_arguments_on(&chain), 0x1_4000_1000);
        assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
    }
}

/// A target both a `jmp` and a conditional jump reach counts once, so eight of
/// them leave room for a ninth.
#[test]
fn a_target_of_two_jumps_leaves_room_for_another() {
    const PAIR: usize = 15;
    const FIRST: usize = 0x90;
    let mut jumps = Vec::new();
    let distance = |at: usize, target: usize| lo32(from_usize(target - at)).to_le_bytes();
    for nth in 0..8 {
        let target = FIRST + 16 * nth;
        jumps.extend([
            0xff, 0xca, // ASM: dec edx
            0x75, 0x0b, // ASM: jnz the next pair
            0x0f, 0x84, // ASM: jz the target
        ]);
        jumps.extend(distance(PAIR * nth + 10, target));
        jumps.push(0xe9); // ASM: jmp the same target
        jumps.extend(distance(PAIR * (nth + 1), target));
    }
    jumps.extend([
        0x85, 0xd2, // ASM: test edx,edx
        0x0f, 0x84, // ASM: jz the ninth
    ]);
    jumps.extend(distance(PAIR * 8 + 8, FIRST + 16 * 8));
    jumps.push(0xc3); // ASM: ret
    let mut chain: Vec<&[u8]> = vec![&jumps];
    chain.extend([&[0xc3][..]; 8]); // ASM: ret
    chain.push(&ADDS);
    let text = runs_agree(&hands_its_arguments_on(&chain), 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
}

/// Every function on the way takes the word the last one reads, so the call
/// passes it and the caller does not return the 1 it stored.
#[test]
fn an_argument_changed_two_jumps_on_is_not_read_as_stored() {
    let p = hands_its_arguments_on(&[&WORKS, &WORKS, &ADDS]);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
    for entry in [0x1_4000_1040, 0x1_4000_1050] {
        let text = decompiled(&p, entry);
        assert!(text.contains("a5"), "{entry:#x}: {text}");
    }
}

/// A store behind a call that pops its own argument changes the word, though
/// the function that stores is not known to take one.
#[test]
fn an_argument_changed_behind_a_popping_call_past_a_jump_is_not_read_as_stored() {
    let mut code = pops_its_argument(&[
        0x33, 0xc0, // ASM: xor eax,eax
        0xe9, 0x09, 0x00, 0x00, 0x00, // ASM: jmp 0x401030
    ]);
    code.resize(0x30, 0xcc);
    code.extend([
        0x6a, 0x00, // ASM: push 0
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x89, 0x44, 0x24, 0x04, // ASM: mov [esp+4],eax
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend([
        0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov eax,5
        0xc2, 0x04, 0x00, // ASM: ret 4
    ]);
    let mut p = raw::image(Arch::X86, &code, &[]);
    p.function_ranges = vec![
        (0x40_1000, 0x40_1013),
        (0x40_1020, 0x40_1027),
        (0x40_1030, 0x40_103c),
        (0x40_1040, 0x40_1048),
    ];
    let text = runs_agree(&p, 0x40_1000);
    assert!(text.contains("arg_after_call(0x401009, 0)"), "{text}");
}

/// The words an import takes through its slot count two jumps on, though no
/// block says where the jump through a slot goes.
#[test]
fn words_handed_on_to_an_import_slot_are_parameters() {
    let mut code = WORKS.to_vec();
    code.resize(0x10, 0xcc);
    code.extend([
        0xff, 0xc1, // ASM: inc ecx
        0xff, 0x25, 0xe8, 0x0f, 0x00, 0x00, // ASM: jmp [0x402000]
    ]);
    let mut p = raw::image(Arch::X86_64, &code, &[0; 8]);
    p.format = BinaryFormat::Pe;
    p.function_ranges = vec![(0x40_1000, 0x40_1007), (0x40_1010, 0x40_1018)];
    p.symbols = vec![Symbol {
        name: "KERNEL32.dll!MultiByteToWideChar".to_owned(),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("a6"), "{text}");
}

/// Returns whether the caller's text tells that its argument changes in the
/// one target that changes it, of seventeen a function jumps on to.
///
/// # Arguments
///
/// * `nth` - Which target changes it, from 0.
/// * `before` - The functions that hand the argument on to the one that jumps
///   to the targets.
fn tells_of_target(nth: usize, before: &[&[u8]]) -> bool {
    let mut jumps = Vec::new();
    for target in 0..17u32 {
        jumps.extend([
            0xff, 0xc9, // ASM: dec ecx
            0x75, 0x05, // ASM: jnz past the jump
            0xe9, // ASM: jmp the target, sixteen bytes after the one before
        ]);
        jumps.extend((0xa0 + 16 * target - 9 * (target + 1)).to_le_bytes());
    }
    jumps.push(0xc3); // ASM: ret
    let mut chain = before.to_vec();
    chain.push(&jumps);
    let keeps = [
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    chain.extend((0..17).map(|n| if n == nth { &ADDS[..] } else { &keeps[..] }));
    decompiled(&hands_its_arguments_on(&chain), 0x1_4000_1000).contains("arg_after_call")
}

/// Sixteen functions are searched for what changes a word, those on the way
/// among them, and none after.
#[test]
fn a_changed_argument_is_searched_for_in_sixteen_functions() {
    assert!(tells_of_target(15, &[]));
    assert!(!tells_of_target(16, &[]));
    assert!(tells_of_target(14, &[&WORKS]));
    assert!(!tells_of_target(15, &[&WORKS]));
}

/// A prototype stated for the import that the second function calls says where
/// its stack pointer stands after, so the caller's text built before is not
/// kept.
#[test]
fn an_edit_past_a_tail_jump_reaches_the_callers_text() {
    let mut callee = vec![
        0xe9, 0x0b, 0x00, 0x00, 0x00, // ASM: jmp 0x401030
    ];
    callee.resize(0x10, 0xcc);
    callee.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x6a, 0x00, // ASM: push 0
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x83, 0x44, 0x24, 0x04, 0x01, // ASM: add dword [esp+4],1
        0xc3, // ASM: ret
    ]);
    let mut p = raw::image(Arch::X86, &pops_its_argument(&callee), &[0; 4]);
    p.function_ranges = vec![
        (0x40_1000, 0x40_1013),
        (0x40_1020, 0x40_1025),
        (0x40_1030, 0x40_1042),
    ];
    p.symbols = vec![Symbol {
        name: "fake.dll!Foo".to_owned(),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    }];
    let before = Overlay {
        enum_source: EnumSource::Binary,
        ..Overlay::default()
    };
    let mut after = before.clone();
    let proto = Proto::parse("void __stdcall Foo(int a)").expect("a prototype");
    after.prototypes.insert(0x40_2000, proto);
    let text =
        |a: &Analysis, o: &Overlay| decompile_named(&p, a, o, 0x40_1000).expect("decompiles");
    let a = Analysis::compute(&p);
    let unstated = text(&a, &before);
    assert!(!unstated.contains("arg_after_call"), "{unstated}");
    a.derived.moved(&a, &before, &after);
    let stated = text(&a, &after);
    assert!(stated.contains("arg_after_call(0x401009, 0)"), "{stated}");
    assert_eq!(stated, text(&Analysis::compute(&p), &after));
}

/// Two functions that jump to each other end the search for what changes the
/// word, which the second of them clears.
#[test]
fn an_argument_changed_in_a_cycle_of_tail_jumps_is_not_read_as_stored() {
    let p = hands_its_arguments_on(&[
        &[
            0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
            0xe9, 0x07, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
        ],
        &[
            0x83, 0x64, 0x24, 0x28, 0x00, // ASM: and dword [rsp+0x28],0
            0x85, 0xc0, // ASM: test eax,eax
            0x74, 0x05, // ASM: jz 0x14000105e
            0xe9, 0xe2, 0xff, 0xff, 0xff, // ASM: jmp 0x140001040
            0xc3, // ASM: ret
        ],
    ]);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
}

/// A jump with a register still saved puts the target's first stack word one
/// below the caller's, in the home space, so the argument keeps its value.
#[test]
fn an_argument_kept_past_a_jump_from_an_open_frame_keeps_its_value() {
    let p = hands_its_arguments_on(&[
        &[
            0x53, // ASM: push rbx
            0xe9, 0x0a, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
        ],
        &[
            0x01, 0x4c, 0x24, 0x28, // ASM: add [rsp+0x28],ecx
            0x5b, // ASM: pop rbx
            0xc3, // ASM: ret
        ],
    ]);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(!text.contains("arg_after_call"), "{text}");
}

/// A callee that only reads its argument leaves the stored value known.
#[test]
fn an_argument_its_callee_only_reads_keeps_its_value() {
    let wide = returns_its_fifth_argument(&[
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
        0xc3, // ASM: ret
    ]);
    let narrow = pops_its_argument(&[
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ]);
    for text in [
        runs_agree(&program64(&wide), 0x1_4000_1000),
        runs_agree(&raw::image(Arch::X86, &narrow, &[]), 0x40_1000),
    ] {
        assert!(!text.contains("arg_after_call"), "{text}");
    }
}
