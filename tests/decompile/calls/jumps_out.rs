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
fn named(mut p: Program, base: u64) -> Program {
    p.symbols = [("third", 0x30), ("fourth", 0x40)]
        .map(|(name, at)| Symbol {
            name: name.to_owned(),
            addr: base + at,
            kind: SymbolKind::Local,
        })
        .to_vec();
    p
}

/// Tells whether the callee hands rax back untouched.
///
/// # Arguments
///
/// * `p` - The image.
fn keeps_rax(p: &Program) -> bool {
    Analysis::compute(p)
        .function(CALLEE)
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
        assert!(keeps_rax(&p));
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

/// A jump out keeps rax when the whole chain of jumps after it does. One
/// through a register may lead to a function that writes it, and one to a
/// function that never returns leads to no caller.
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
    for (callee, third, fourth, keeps) in [
        (&BRANCHES[..], &hands_on[..], &STORES[..], true),
        (&BRANCHES[..], &hands_on[..], &SETS_EAX[..], false),
        (&through[..], &STORES[..], &STORES[..], false),
        (&BRANCHES[..], &stops[..], &STORES[..], true),
    ] {
        let code = laid_out(&[&LOADS, callee, third, fourth]);
        assert_eq!(keeps_rax(&named(program64(&code), CALLER)), keeps);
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
        assert_eq!(keeps_rax(&p), keeps, "{callee:x?} {cookie:x?}");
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
