//! Result registers across a call to a function that may leave by a jump:
//! they hold the caller's value only when the function jumped to leaves
//! them alone too.

use borer_engine::analysis::Analysis;
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};

use crate::decompiled::{decompiled, program64, program64_with_data};
use crate::program32;

/// Where the caller starts.
const CALLER: u64 = 0x1_4000_1000;
/// Where the caller of a 32-bit image starts.
const CALLER32: u64 = 0x40_1000;
/// Where the function it calls starts.
const CALLEE: u64 = CALLER + 0x20;
/// Where the image keeps the word a cookie check compares with.
const COOKIE: u64 = 0x1_4000_2000;

/// `test ecx,ecx; jne +0x30; ret`: returns, or leaves for the function at
/// 0x30.
const BRANCHES: [u8; 5] = [0x85, 0xc9, 0x75, 0x0c, 0xc3]; // ASM: test ecx,ecx; jne 0x30; ret
/// `mov [rdx],5; ret`: writes no register.
const STORES: [u8; 7] = [0xc7, 0x02, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov dword [rdx],5; ret
/// `mov eax,5; ret`.
const SETS_EAX: [u8; 6] = [0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov eax,5; ret
/// `mov eax,[rcx]; call 0x20; ret`.
const LOADS: [u8; 8] = [0x8b, 0x01, 0xe8, 0x19, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov eax,[rcx]; call 0x20; ret

/// `jmp rax` as a retpoline: the code it calls returns to rax, and the loop
/// after the call catches speculation alone.
const RETPOLINE: [u8; 17] = [
    0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call +7, past the loop
    0xf3, 0x90, // ASM: pause
    0x0f, 0xae, 0xe8, // ASM: lfence
    0xeb, 0xf9, // ASM: jmp back to the pause
    0x48, 0x89, 0x04, 0x24, // ASM: mov [rsp],rax
    0xc3, // ASM: ret
];

/// [`RETPOLINE`] with a trap in the loop's place.
const TRAPPED: [u8; 17] = [
    0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call +7, past the traps
    0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3, seven times
    0x48, 0x89, 0x04, 0x24, // ASM: mov [rsp],rax
    0xc3, // ASM: ret
];

/// Lays functions out 16 bytes apart from the second on, which is at 0x20.
///
/// # Arguments
///
/// * `functions` - The caller, the callee and the functions at 0x30, 0x40.
fn laid_out(functions: &[&[u8]]) -> Vec<u8> {
    let mut code = Vec::new();
    for (k, function) in functions.iter().enumerate() {
        code.resize(if k == 0 { 0 } else { (k + 1) * 0x10 }, 0xcc);
        code.extend_from_slice(function);
    }
    code
}

/// Names the functions at 0x30 and 0x40, so each is known to start there.
///
/// # Arguments
///
/// * `p` - The image.
/// * `base` - Where its code starts.
fn named(p: Program, base: u64) -> Program {
    named_at(p, base, &[0x30, 0x40])
}

/// Names a function at each offset, so each is known to start there.
///
/// # Arguments
///
/// * `p` - The image.
/// * `base` - Where its code starts.
/// * `starts` - The offsets from there.
fn named_at(mut p: Program, base: u64, starts: &[u64]) -> Program {
    let symbols = starts.iter().map(|at| Symbol {
        name: format!("at_{at:x}"),
        addr: base + at,
        kind: SymbolKind::Local,
    });
    p.symbols = symbols.collect();
    p
}

/// Builds a 32-bit image with a word of data at 0x402000.
///
/// # Arguments
///
/// * `code` - The bytes at 0x401000.
/// * `word` - The word.
fn program32_holding(code: &[u8], word: u32) -> Program {
    let mut bytes = code.to_vec();
    bytes.resize(0x1000, 0);
    bytes.extend(word.to_le_bytes());
    let mut p = Program::raw(
        bytes,
        Arch::X86,
        0x40_0000,
        Some(CALLER32),
        vec![
            Section::mapped(".text", CALLER32, 0, 0x1000, false, true),
            Section::mapped(".data", 0x40_2000, 0x1000, 4, true, false),
        ],
    );
    p.format = BinaryFormat::Pe;
    p
}

/// Tells whether the callee hands rax back untouched.
///
/// # Arguments
///
/// * `p` - The image.
/// * `base` - Where its code starts.
fn keeps_rax(p: &Program, base: u64) -> bool {
    Analysis::compute(p)
        .function(base + 0x20)
        .is_some_and(|f| f.preserves_rax)
}

/// A value loaded before a call stays the caller's result when both the
/// callee and the function it jumps out to leave rax alone.
#[test]
fn a_result_register_no_jump_out_writes_survives_the_call() {
    let adds = [&LOADS[..7], &[0x83, 0xc0, 0x01, 0xc3]].concat(); // ASM: add eax,1; ret
    for caller in [&LOADS[..], &adds[..]] {
        let p = named(
            program64(&laid_out(&[caller, &BRANCHES, &STORES, &[0xc3]])),
            CALLER,
        );
        assert!(keeps_rax(&p, CALLER));
        let text = decompiled(&p, CALLER);
        assert!(text.contains("*(uint32_t*)a1"), "{text}");
        assert!(text.contains("return "), "{text}");
        assert!(!text.contains("= sub_140001020("), "{text}");
        assert!(!text.contains("return sub_140001020("), "{text}");
        assert!(!text.contains(") + 1"), "{text}");
    }
}

/// A register the function jumped out to writes is lost, whether the `jne`
/// itself leaves or leads to the `jmp` that does.
#[test]
fn a_result_register_written_past_a_jump_out_is_lost_at_the_call() {
    let jumps = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x75, 0x01, // ASM: jne 0x25
        0xc3, // ASM: ret
        0xe9, 0x06, 0x00, 0x00, 0x00, // ASM: jmp 0x30
    ];
    let loads_float = [
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x20
        0xc3, // ASM: ret
    ];
    let zero = [0x0f, 0x57, 0xc0, 0xc3]; // ASM: xorps xmm0,xmm0; ret
    for callee in [&BRANCHES[..], &jumps[..]] {
        for (caller, sets) in [(&LOADS[..], &SETS_EAX[..]), (&loads_float[..], &zero[..])] {
            let code = laid_out(&[caller, callee, sets, &[0xc3]]);
            let text = decompiled(&named(program64(&code), CALLER), CALLER);
            let returned = text
                .lines()
                .filter_map(|l| l.trim_start().strip_prefix("return "))
                .all(|value| value.starts_with("sub_140001020("));
            assert!(text.contains("sub_140001020("), "{text}");
            assert!(returned, "{text}");
        }
    }
}

/// The caller reads rdx after the call: the callee's second result when the
/// function jumped out to sets it, else the caller's own value.
#[test]
fn rdx_is_handed_back_when_a_jump_out_writes_it() {
    let caller = [
        0x8b, 0x11, // ASM: mov edx,[rcx]
        0xe8, 0x19, 0x00, 0x00, 0x00, // ASM: call 0x20
        0x89, 0xd0, // ASM: mov eax,edx
        0xc3, // ASM: ret
    ];
    let stores = [0x41, 0xc7, 0x00, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov dword [r8],5; ret
    let sets = [0xba, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov edx,5; ret
    for (third, handed_back) in [(&stores[..], false), (&sets[..], true)] {
        let code = laid_out(&[&caller, &BRANCHES, third, &[0xc3]]);
        let a = Analysis::compute(&named(program64(&code), CALLER));
        let callee = a.function(CALLEE);
        assert_eq!(callee.map(|f| f.hands_back_rdx), Some(handed_back));
    }
}

/// A jump out keeps rax when the whole chain of jumps after it does, a chain
/// that comes back to the callee among them.
///
/// One through a register may lead to a function that writes it, and one to
/// a function that never returns leads to no caller.
#[test]
fn where_a_jump_out_leads_decides_what_it_keeps() {
    let through = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x75, 0x01, // ASM: jne 0x25
        0xc3, // ASM: ret
        0xff, 0xe2, // ASM: jmp rdx
    ];
    let hands_on = [0xeb, 0x0e]; // ASM: jmp 0x40
    let stops = [0xb8, 0x05, 0x00, 0x00, 0x00, 0x0f, 0x0b]; // ASM: mov eax,5; ud2
    let back = [0x85, 0xd2, 0x75, 0xec, 0xc3]; // ASM: test edx,edx; jne 0x20; ret
    let back_or_sets = [&back[..4], &SETS_EAX].concat();
    for (callee, third, fourth, keeps) in [
        (&BRANCHES[..], &hands_on[..], &STORES[..], true),
        (&BRANCHES[..], &hands_on[..], &SETS_EAX[..], false),
        (&through[..], &STORES[..], &STORES[..], false),
        (&BRANCHES[..], &stops[..], &STORES[..], true),
        (&BRANCHES[..], &back[..], &STORES[..], true),
        (&BRANCHES[..], &back_or_sets[..], &STORES[..], false),
    ] {
        let code = laid_out(&[&LOADS, callee, third, fourth]);
        assert_eq!(keeps_rax(&named(program64(&code), CALLER), CALLER), keeps);
    }
}

/// A callee that writes only a part of rdx, or only on a condition, hands it
/// back to a caller that reads it.
#[test]
fn a_partial_write_of_rdx_hands_it_back() {
    let caller = [
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x20
        0x0f, 0xb6, 0xc2, // ASM: movzx eax,dl
        0xc3, // ASM: ret
    ];
    let flag = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x06, // ASM: je 0x2a
        0x8b, 0xc1, // ASM: mov eax,ecx
        0xb2, 0x01, // ASM: mov dl,1
        0xeb, 0x04, // ASM: jmp 0x2e
        0x31, 0xc0, // ASM: xor eax,eax
        0xb2, 0x00, // ASM: mov dl,0
        0xc3, // ASM: ret
    ];
    let word = [0x8b, 0xc1, 0x66, 0xba, 0x05, 0x00, 0xc3]; // ASM: mov eax,ecx; mov dx,5; ret
    let chosen = [
        0x8b, 0xc1, // ASM: mov eax,ecx
        0x85, 0xc9, // ASM: test ecx,ecx
        0x0f, 0x44, 0xd1, // ASM: cmove edx,ecx
        0xc3, // ASM: ret
    ];
    let extends = [0x8b, 0xc1, 0x99, 0xc3]; // ASM: mov eax,ecx; cdq; ret
    let swaps = [0x8b, 0xc1, 0x87, 0xd1, 0xc3]; // ASM: mov eax,ecx; xchg ecx,edx; ret
    let pops = [0x8b, 0xc1, 0x51, 0x5a, 0xc3]; // ASM: mov eax,ecx; push rcx; pop rdx; ret
    let compares = [0x8b, 0xc1, 0x80, 0xfa, 0x01, 0xc3]; // ASM: mov eax,ecx; cmp dl,1; ret
    for (callee, handed_back) in [
        (&flag[..], true),
        (&word[..], true),
        (&chosen[..], true),
        (&extends[..], true),
        (&swaps[..], true),
        (&pops[..], true),
        (&compares[..], false),
    ] {
        let a = Analysis::compute(&program64(&laid_out(&[&caller, callee])));
        let found = a.function(CALLEE).map(|f| f.hands_back_rdx);
        assert_eq!(found, Some(handed_back), "{callee:x?}");
    }
}

/// A jump to the thunk of an import that never returns leads to no caller.
/// One to the thunk of any other import may write rax.
#[test]
fn a_jump_to_a_thunk_that_never_returns_keeps_the_register() {
    let thunk = [0xff, 0x25, 0xca, 0x0f, 0x00, 0x00]; // ASM: jmp [0x140002000]
    let calls_it = [0xe8, 0xeb, 0xff, 0xff, 0xff, 0xc3]; // ASM: call 0x30; ret
    let code = laid_out(&[&LOADS, &BRANCHES, &thunk, &calls_it]);
    for (import, keeps) in [
        ("KERNEL32.dll!ExitProcess", true),
        ("KERNEL32.dll!GetTickCount", false),
    ] {
        let mut p = program64_with_data(&code, &[0; 8]);
        p.symbols = [
            (import, COOKIE, SymbolKind::Import),
            ("fourth", CALLER + 0x40, SymbolKind::Local),
        ]
        .map(|(name, addr, kind)| Symbol {
            name: name.to_owned(),
            addr,
            kind,
        })
        .to_vec();
        let a = Analysis::compute(&p);
        let thunk = a.function(CALLER + 0x30).and_then(|f| f.thunk);
        assert_eq!(thunk, Some(COOKIE), "{import}");
        assert_eq!(keeps_rax(&p, CALLER), keeps, "{import}");
    }
}

/// 32-bit code compares with the cookie and returns, as any function that
/// jumps out when its argument is not some global does.
///
/// So only the cookie the image states tells the two apart, or without one
/// the default cookie the file holds there. Any other keeps its own name, and
/// the text its call.
#[test]
fn a_32_bit_cookie_check_is_one_only_by_its_cookie() {
    let check = [
        0x3b, 0x0d, 0x00, 0x20, 0x40, 0x00, // ASM: cmp ecx,[0x402000]
        0x75, 0x08, // ASM: jne 0x30
        0xc3, // ASM: ret
    ];
    let code = laid_out(&[&LOADS, &check, &SETS_EAX, &[0xc3]]);
    for (held, cookie, keeps) in [
        (0, Some(0x40_2000), true),
        (0xbb40_e64e, Some(0x40_2004), false),
        (0, None, false),
        (0xbb40_e64e, None, true),
    ] {
        let mut p = named(program32_holding(&code, held), CALLER32);
        p.headers.security_cookie = cookie;
        assert_eq!(keeps_rax(&p, CALLER32), keeps, "{held:x} {cookie:x?}");
        let text = decompiled(&p, CALLER32);
        let called = text.contains("return sub_401020(a1);");
        assert_eq!(called, !keeps, "{held:x} {cookie:x?}: {text}");
    }
}

/// A far jump leaves for a segment the program does not name, so it may
/// lead to code that writes the register.
#[test]
fn a_far_jump_out_loses_the_register() {
    let far = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x75, 0x01, // ASM: jne 0x25
        0xc3, // ASM: ret
        0xea, 0x00, 0x20, 0x40, 0x00, 0x33, 0x00, // ASM: jmp 0x33:0x402000
    ];
    for (callee, keeps) in [(&far[..5], true), (&far[..], false)] {
        let code = laid_out(&[&LOADS, callee, &STORES, &[0xc3]]);
        let p = named(program32(&code), CALLER32);
        assert_eq!(keeps_rax(&p, CALLER32), keeps, "{callee:x?}");
    }
}

/// A stack-cookie check's jump to its failure report keeps the registers,
/// though the report looks as if it returned. No other jump does.
///
/// Without a stated cookie the global has to hold the default one or the
/// check to have its whole shape: `if (p != g_current) switch_to(p);`
/// compares with a global too.
#[test]
fn only_a_cookie_check_s_own_failure_jump_is_no_way_out() {
    let short = [
        0x48, 0x3b, 0x0d, 0xd9, 0x0f, 0x00, 0x00, // ASM: cmp rcx,[0x140002000]
        0x75, 0x07, // ASM: jne 0x30
        0xc3, // ASM: ret
    ];
    let whole = [
        &short[..9],
        &[0x48, 0xc1, 0xc1, 0x10], // ASM: rol rcx,0x10
        &[0xc3],                   // ASM: ret
    ]
    .concat();
    let second = [
        &short[..9],
        &[0x84, 0xc9], // ASM: test cl,cl
        &[0x75, 0x13], // ASM: jne 0x40
        &[0xc3],       // ASM: ret
    ]
    .concat();
    let default = 0x2b99_2ddf_a232_u64;
    for (callee, held, cookie, keeps) in [
        (&short[..], default, Some(COOKIE), true),
        (&short[..], default, Some(COOKIE + 8), false),
        (&short[..], default, None, true),
        (&short[..], default + 1, None, false),
        (&whole[..], default + 1, None, true),
        (&second[..], default, Some(COOKIE), false),
    ] {
        let code = laid_out(&[&LOADS, callee, &SETS_EAX, &SETS_EAX]);
        let mut p = named(program64_with_data(&code, &held.to_le_bytes()), CALLER);
        p.headers.security_cookie = cookie;
        assert_eq!(
            keeps_rax(&p, CALLER),
            keeps,
            "{callee:x?} {held:x} {cookie:x?}"
        );
    }
}

/// A value kept on the x87 stack is no longer on its top after a call whose
/// callee pushes another before it jumps out. A callee that jumps out to one
/// that leaves the stack alone keeps it.
#[test]
fn an_x87_value_is_lost_at_a_call_that_pushes_before_a_jump_out() {
    let caller = [
        0xd9, 0xe8, // ASM: fld1
        0xe8, 0x19, 0x00, 0x00, 0x00, // ASM: call 0x20
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xd9, 0x18, // ASM: fstp dword [eax]
        0xc3, // ASM: ret
    ];
    let pushes = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x75, 0x01, // ASM: jne 0x25
        0xc3, // ASM: ret
        0xd9, 0xe8, // ASM: fld1
        0xe9, 0x04, 0x00, 0x00, 0x00, // ASM: jmp 0x30
    ];
    let sets = [0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov eax,5; ret
    for (callee, kept) in [(&BRANCHES[..], true), (&pushes[..], false)] {
        let code = laid_out(&[&caller, callee, &sets, &[0xc3]]);
        let text = decompiled(&named(program32(&code), CALLER32), CALLER32);
        let stored = text
            .lines()
            .any(|l| l.trim_start().starts_with("*(float*)") && l.ends_with(" = 1.0f;"));
        assert_eq!(stored, kept, "{text}");
    }
}

/// A function that shows no way out may still have one, so a jump to it
/// loses the register.
///
/// The first two are retpoline thunks, `jmp rax` by way of the return
/// address. The third runs on into the function after it.
#[test]
fn a_jump_out_to_a_way_out_not_seen_loses_the_register() {
    let runs_on = [0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov eax,5; ret
    for (third, starts) in [
        (&RETPOLINE[..], &[0x30][..]),
        (&TRAPPED[..], &[0x30][..]),
        (&runs_on[..], &[0x30, 0x35][..]),
    ] {
        let code = laid_out(&[&LOADS, &BRANCHES, third]);
        let p = named_at(program64(&code), CALLER, starts);
        assert!(!keeps_rax(&p, CALLER), "{third:x?}");
        let text = decompiled(&p, CALLER);
        assert!(!text.contains("return *(uint32_t*)a1"), "{text}");
    }
}

/// A function that runs on into the next one hands back what that one does,
/// so the register survives only where the next leaves it alone.
#[test]
fn a_result_survives_a_run_on_into_a_function_that_keeps_it() {
    let runs_on = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x75, 0x01, // ASM: jne 0x25
        0xc3, // ASM: ret
        0x90, // ASM: nop, and on into the function at 0x26
    ];
    for (next, keeps) in [(&STORES[..], true), (&SETS_EAX[..], false)] {
        let code = laid_out(&[&LOADS, &[&runs_on[..], next].concat()]);
        let p = named_at(program64(&code), CALLER, &[0x26]);
        assert_eq!(keeps_rax(&p, CALLER), keeps, "{next:x?}");
        let text = decompiled(&p, CALLER);
        assert_eq!(text.contains("return sub_140001020("), !keeps, "{text}");
    }
}

/// A function that returns on one path and leaves by a retpoline of its own
/// on the other may come back with any register written.
#[test]
fn a_retpoline_beside_a_ret_loses_the_register() {
    let returns = [0x85, 0xc9, 0x75, 0x01, 0xc3]; // ASM: test ecx,ecx; jne 0x25; ret
    for retpoline in [RETPOLINE, TRAPPED] {
        let callee = [&returns[..], &retpoline[..]].concat();
        let p = program64(&laid_out(&[&LOADS, &callee]));
        assert!(!keeps_rax(&p, CALLER), "{retpoline:x?}");
    }
}

/// A retpoline that jumps through memory pushes the target and drops the
/// return address above it, so it too loses the register beside a `ret`.
#[test]
fn a_retpoline_through_memory_loses_the_register() {
    let opens = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x75, 0x01, // ASM: jne 0x25
        0xc3, // ASM: ret
    ];
    let traps = [
        0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call +7, past the loop
        0xf3, 0x90, // ASM: pause
        0x0f, 0xae, 0xe8, // ASM: lfence
        0xeb, 0xf9, // ASM: jmp back to the pause
    ];
    let pushes = [0xff, 0x35, 0xd5, 0x0f, 0x00, 0x00]; // ASM: push [0x140002000]
    let pushes32 = [0xff, 0x35, 0x00, 0x20, 0x40, 0x00]; // ASM: push [0x402000]
    let callee = |push: &[u8], drops: &[u8]| {
        laid_out(&[
            &LOADS,
            &[&opens[..], push, &traps[..], drops, &[0xc3]].concat(),
        ])
    };
    for drops in [
        &[0x48, 0x8d, 0x64, 0x24, 0x08][..], // ASM: lea rsp,[rsp+8]
        &[0x48, 0x83, 0xc4, 0x08][..],       // ASM: add rsp,8
    ] {
        let p = program64_with_data(&callee(&pushes, drops), &[0; 8]);
        assert!(!keeps_rax(&p, CALLER), "{drops:x?}");
        let text = decompiled(&p, CALLER);
        assert!(text.contains("return sub_140001020(a1);"), "{text}");
    }
    for drops in [
        &[0x8d, 0x64, 0x24, 0x04][..], // ASM: lea esp,[esp+4]
        &[0x83, 0xc4, 0x04][..],       // ASM: add esp,4
    ] {
        let p = program32_holding(&callee(&pushes32, drops), 0);
        assert!(!keeps_rax(&p, CALLER32), "{drops:x?}");
    }
}

/// A callee that pushes on the x87 stack and runs on into the next function
/// leaves another value on its top.
#[test]
fn an_x87_value_is_lost_at_a_call_that_runs_on_into_the_next_function() {
    let caller = [
        0xd9, 0xe8, // ASM: fld1
        0xe8, 0x19, 0x00, 0x00, 0x00, // ASM: call 0x20
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xd9, 0x18, // ASM: fstp dword [eax]
        0xc3, // ASM: ret
    ];
    let pushes = [0xd9, 0xee, 0xc3]; // ASM: fldz; ret
    let code = laid_out(&[&caller, &pushes]);
    let p = named_at(program32(&code), CALLER32, &[0x22]);
    let text = decompiled(&p, CALLER32);
    assert!(!text.contains(" = 1.0f;"), "{text}");
}

/// A function that checks its stack cookie before it returns keeps its
/// result, though the image states no cookie.
///
/// The failure report looks as if it returned, once as a function of its own
/// and once read as a part of the check.
#[test]
fn a_result_survives_a_check_of_the_default_cookie() {
    let caller = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp,esp
        0x51, // ASM: push ecx
        0xa1, 0x00, 0x20, 0x40, 0x00, // ASM: mov eax,[0x402000]
        0x33, 0xc5, // ASM: xor eax,ebp
        0x89, 0x45, 0xfc, // ASM: mov [ebp-4],eax
        0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov eax,5
        0x8b, 0x4d, 0xfc, // ASM: mov ecx,[ebp-4]
        0x33, 0xcd, // ASM: xor ecx,ebp
        0xe8, 0x13, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x8b, 0xe5, // ASM: mov esp,ebp
        0x5d, // ASM: pop ebp
        0xc3, // ASM: ret
    ];
    let check = [
        0x3b, 0x0d, 0x00, 0x20, 0x40, 0x00, // ASM: cmp ecx,[0x402000]
        0x75, 0x01, // ASM: jne 0x401039
        0xc3, // ASM: ret
        0xe9, 0x02, 0x00, 0x00, 0x00, // ASM: jmp 0x401040
    ];
    let mut code = caller.to_vec();
    code.resize(0x30, 0xcc);
    code.extend(check);
    code.resize(0x40, 0xcc);
    code.extend(SETS_EAX);
    for starts in [&[][..], &[0x40][..]] {
        let p = named_at(program32_holding(&code, 0xbb40_e64e), CALLER32, starts);
        let text = decompiled(&p, CALLER32);
        assert!(text.contains("return 5;"), "{text}");
    }
}

/// The kernel hands the result of `int 0x80` back in eax, so a function that
/// makes one keeps nothing its caller had there.
#[test]
fn a_system_call_writes_the_result_register() {
    let caller = [
        0xb8, 0x14, 0x00, 0x00, 0x00, // ASM: mov eax,20
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x20
        0xc3, // ASM: ret
    ];
    let calls_kernel = [0xcd, 0x80, 0xc3]; // ASM: int 0x80; ret
    let p = program64(&laid_out(&[&caller, &calls_kernel]));
    assert!(!keeps_rax(&p, CALLER));
    let text = decompiled(&p, CALLER);
    assert!(text.contains("return sub_140001020("), "{text}");
}
