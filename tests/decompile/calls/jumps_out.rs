//! Result registers across a call to a function that may leave by a jump:
//! they hold the caller's value only when the function jumped to leaves
//! them alone too.

use borer_engine::analysis::Analysis;
use borer_engine::program::{Program, Symbol, SymbolKind};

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
    let compares = [0x8b, 0xc1, 0x80, 0xfa, 0x01, 0xc3]; // ASM: mov eax,ecx; cmp dl,1; ret
    for (callee, handed_back) in [
        (&flag[..], true),
        (&word[..], true),
        (&chosen[..], true),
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
/// jumps out when its argument is not some global does, so only the cookie
/// the image states tells the two apart.
#[test]
fn a_32_bit_cookie_check_is_one_only_by_the_stated_cookie() {
    let check = [
        0x3b, 0x0d, 0x00, 0x20, 0x40, 0x00, // ASM: cmp ecx,[0x402000]
        0x75, 0x08, // ASM: jne 0x30
        0xc3, // ASM: ret
    ];
    let code = laid_out(&[&LOADS, &check, &SETS_EAX, &[0xc3]]);
    for (cookie, keeps) in [
        (Some(0x40_2000), true),
        (Some(0x40_2004), false),
        (None, false),
    ] {
        let mut p = named(program32(&code), CALLER32);
        p.headers.security_cookie = cookie;
        assert_eq!(keeps_rax(&p, CALLER32), keeps, "{cookie:x?}");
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
/// The image states its cookie in one half of the cases. Without that only
/// the whole shape counts: `if (p != g_current) switch_to(p);` compares
/// with a global too.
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
    for (callee, cookie, keeps) in [
        (&short[..], Some(COOKIE), true),
        (&short[..], Some(COOKIE + 8), false),
        (&short[..], None, false),
        (&whole[..], None, true),
        (&second[..], Some(COOKIE), false),
    ] {
        let code = laid_out(&[&LOADS, callee, &SETS_EAX, &SETS_EAX]);
        let data = 0x2b99_2ddf_a232_u64.to_le_bytes();
        let mut p = named(program64_with_data(&code, &data), CALLER);
        p.headers.security_cookie = cookie;
        assert_eq!(keeps_rax(&p, CALLER), keeps, "{callee:x?} {cookie:x?}");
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
/// The first is a retpoline thunk, `jmp rax` by way of the return address.
/// The second runs on into the function after it.
#[test]
fn a_jump_out_to_a_way_out_not_seen_loses_the_register() {
    let runs_on = [0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov eax,5; ret
    for (third, starts) in [
        (&RETPOLINE[..], &[0x30][..]),
        (&runs_on[..], &[0x30, 0x35][..]),
    ] {
        let code = laid_out(&[&LOADS, &BRANCHES, third]);
        let p = named_at(program64(&code), CALLER, starts);
        assert!(!keeps_rax(&p, CALLER), "{third:x?}");
        let text = decompiled(&p, CALLER);
        assert!(!text.contains("return *(uint32_t*)a1"), "{text}");
    }
}

/// A function that returns on one path and leaves by a retpoline of its own
/// on the other may come back with any register written.
#[test]
fn a_retpoline_beside_a_ret_loses_the_register() {
    let callee = [&[0x85, 0xc9, 0x75, 0x01, 0xc3], &RETPOLINE[..]].concat(); // ASM: test ecx,ecx; jne 0x25; ret
    let p = named_at(program64(&laid_out(&[&LOADS, &callee])), CALLER, &[]);
    assert!(!keeps_rax(&p, CALLER));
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
