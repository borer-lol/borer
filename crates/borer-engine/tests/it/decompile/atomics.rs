//! Conditions after an atomic: each reads the value the atomic returned, not
//! the memory it changed or the register it replaced.

use super::overlaps::lifted;
use super::{program32, program64};
use borer_engine::analysis::Analysis;
use borer_engine::analysis::decompile::verify::{Fact, Verified, verify, verify_tsv};

/// `movzx eax,al; ret`: returns the condition a `setcc al` left.
const RETURN_AL: [u8; 4] = [0x0f, 0xb6, 0xc0, 0xc3]; // ASM: movzx eax,al; ret

/// The line of an atomic, `result = name(operands);`, in its text.
struct Atomic {
    /// The whole text.
    text: String,
    /// The variable that takes the atomic's result.
    result: String,
    /// The operands, in order.
    operands: Vec<String>,
    /// The statement of the first `if` or `return` after it, whole.
    test: String,
}

impl Atomic {
    /// Finds the call of `name` in a lifted text.
    ///
    /// # Arguments
    ///
    /// * `text` - The text.
    /// * `name` - The intrinsic's name.
    ///
    /// # Panics
    ///
    /// When no line assigns its result.
    fn of(text: String, name: &str) -> Self {
        let call = format!(" = {name}(");
        let (before, after) = text.split_once(&call).unwrap_or_default();
        let (operands, rest) = after.split_once(");").unwrap_or_default();
        let result = before.split_whitespace().next_back().unwrap_or_default();
        assert!(!result.is_empty(), "{name}\n{text}");
        let test = rest
            .lines()
            .map(str::trim)
            .find(|l| l.starts_with("if (") || l.starts_with("return "))
            .unwrap_or_default();
        Self {
            result: result.to_owned(),
            operands: operands.split(", ").map(str::to_owned).collect(),
            test: test.to_owned(),
            text,
        }
    }

    /// Lifts an x64 function and finds the call of `name` in it.
    ///
    /// # Arguments
    ///
    /// * `code` - The function's code.
    /// * `name` - The intrinsic's name.
    fn in_code(code: &[u8], name: &str) -> Self {
        Self::of(lifted(&program64(code), 0x1_4000_1000), name)
    }

    /// Checks that the statement after the atomic branches on `holds` or on
    /// its negation `fails`, and on nothing else.
    ///
    /// # Arguments
    ///
    /// * `holds` - The condition.
    /// * `fails` - Its negation.
    ///
    /// # Panics
    ///
    /// When it does not.
    fn branches_on(&self, holds: &str, fails: &str) {
        let known = [holds, fails].map(|c| format!("if ({c}) {{"));
        assert!(known.contains(&self.test), "{known:?}\n{}", self.text);
    }

    /// Checks that the text copies `value` into `copy` before the atomic.
    ///
    /// # Arguments
    ///
    /// * `copy` - The variable.
    /// * `value` - What it copies.
    ///
    /// # Panics
    ///
    /// When it does not.
    fn copies_before(&self, copy: &str, value: &str) {
        let line = format!("{copy} = {value};");
        let call = format!("{} = ", self.result);
        let at = self.text.find(&line);
        assert_ne!(copy, self.result, "{}", self.text);
        assert!(
            at.is_some_and(|at| self.text[at..].contains(&call)),
            "{line}\n{}",
            self.text
        );
    }
}

/// The release of a reference count in 32-bit code tests the count `xadd`
/// returned.
#[test]
fn an_xadd_release_tests_the_count_it_returned() {
    let text = lifted(
        &program32(&[
            0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
            0x83, 0xc8, 0xff, // ASM: or eax,-1
            0xf0, 0x0f, 0xc1, 0x41, 0x04, // ASM: lock xadd [ecx+4],eax
            0x75, 0x03, // ASM: jne 0x401011
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ]),
        0x40_1000,
    );
    Atomic::of(text, "xadd32").branches_on("eax != 1", "eax == 1");
}

/// The sum an `xadd` branches on adds the addend its register held before,
/// not the old value that replaced it.
#[test]
fn an_xadd_condition_adds_the_register_as_it_was() {
    let xadd = Atomic::in_code(
        &[
            0x89, 0xd0, // ASM: mov eax,edx
            0x45, 0x85, 0xc0, // ASM: test r8d,r8d
            0x74, 0x03, // ASM: je 0x14000100a
            0x44, 0x89, 0xc0, // ASM: mov eax,r8d
            0xf0, 0x0f, 0xc1, 0x01, // ASM: lock xadd [rcx],eax
            0x74, 0x06, // ASM: je 0x140001016
            0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax,2
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
        ],
        "xadd32",
    );
    let (old, add) = (&xadd.result, &xadd.operands[1]);
    xadd.copies_before(add, old);
    let sum = format!("(uint32_t)({old} + {add})");
    xadd.branches_on(&format!("{sum} == 0"), &format!("{sum} != 0"));
}

/// The addend stays the value the register held where another value is
/// written out between: `rbx` moves on before the exchange, and the copy of
/// it in `rax` is not taken for the result `rax` receives.
#[test]
fn an_xadd_addend_outlives_the_register_it_was_copied_from() {
    let xadd = Atomic::in_code(
        &[
            0x48, 0x89, 0xd8, // ASM: mov rax,rbx
            0x48, 0x8b, 0x1f, // ASM: mov rbx,[rdi]
            0xf0, 0x48, 0x0f, 0xc1, 0x01, // ASM: lock xadd [rcx],rax
            0x74, 0x03, // ASM: je 0x140001010
            0x48, 0x01, 0xd8, // ASM: add rax,rbx
            0x48, 0x01, 0xd8, // ASM: add rax,rbx
            0xc3, // ASM: ret
        ],
        "xadd64",
    );
    let (old, add) = (&xadd.result, &xadd.operands[1]);
    xadd.copies_before(add, "rbx");
    xadd.branches_on(
        &format!("{old} + {add} == 0"),
        &format!("{old} + {add} != 0"),
    );
}

/// The carry of an `xadd` is that of the old value and the addend, at each
/// width.
#[test]
fn an_xadd_carry_adds_at_the_width_of_the_exchange() {
    let forms: [(u8, &[u8]); 4] = [
        (8, &[0xf0, 0x0f, 0xc0, 0x11]),        // ASM: lock xadd [rcx],dl
        (16, &[0xf0, 0x66, 0x0f, 0xc1, 0x11]), // ASM: lock xadd [rcx],dx
        (32, &[0xf0, 0x0f, 0xc1, 0x11]),       // ASM: lock xadd [rcx],edx
        (64, &[0xf0, 0x48, 0x0f, 0xc1, 0x11]), // ASM: lock xadd [rcx],rdx
    ];
    for (bits, exchange) in forms {
        let setb: &[u8] = &[0x0f, 0x92, 0xc0]; // ASM: setb al
        let code = [exchange, setb, &RETURN_AL].concat();
        let xadd = Atomic::in_code(&code, &format!("xadd{bits}"));
        let (old, add) = (&xadd.result, &xadd.operands[1]);
        let want = format!("return uaddo{bits}({old}, {add}) != 0;");
        assert_eq!(xadd.test, want, "{}", xadd.text);
    }
}

/// The zero, sign, signed order and parity after an `xadd` read the sum of
/// the old value and the addend at the width of the exchange.
#[test]
fn an_xadd_sum_is_read_by_every_other_condition() {
    let forms: [(u8, &[u8]); 2] = [
        (32, &[0xf0, 0x0f, 0xc1, 0x11]),       // ASM: lock xadd [rcx],edx
        (64, &[0xf0, 0x48, 0x0f, 0xc1, 0x11]), // ASM: lock xadd [rcx],rdx
    ];
    for (bits, exchange) in forms {
        let lifted_with = |setcc: u8| {
            let set: &[u8] = &[0x0f, setcc, 0xc0];
            let code = [exchange, set, &RETURN_AL].concat();
            Atomic::in_code(&code, &format!("xadd{bits}"))
        };
        let xadd = lifted_with(0x94); // ASM: sete al
        let (old, add) = (&xadd.result, &xadd.operands[1]);
        let zero = if bits == 64 {
            format!("return {old} + {add} == 0;")
        } else {
            format!("return (uint{bits}_t)({old} + {add}) == 0;")
        };
        assert_eq!(xadd.test, zero, "{}", xadd.text);
        for (setcc, want) in [
            // ASM: sets al
            (0x98, format!("return (int{bits}_t)({old} + {add}) < 0;")),
            // ASM: setp al
            (0x9a, format!("return parity8({old} + {add});")),
            // ASM: setl al
            (
                0x9c,
                format!(
                    "return (saddo{bits}({old}, {add}) ? (int{bits}_t){old} : (int{bits}_t)({old} + {add})) < 0;"
                ),
            ),
        ] {
            let other = lifted_with(setcc);
            assert_eq!(other.test, want, "{}", other.text);
        }
    }
}

/// The zero test of a 32-bit sum whose carry is read too is cut to 32 bits:
/// an old 1 and an addend of 0xffffffff sum to zero there, not in 64.
#[test]
fn an_xadd_zero_beside_its_carry_is_read_at_its_width() {
    let both = Atomic::in_code(
        &[
            0xf0, 0x0f, 0xc1, 0x11, // ASM: lock xadd [rcx],edx
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x41, 0x0f, 0x92, 0xc0, // ASM: setb r8b
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0x45, 0x0f, 0xb6, 0xc0, // ASM: movzx r8d,r8b
            0x44, 0x01, 0xc0, // ASM: add eax,r8d
            0xc3, // ASM: ret
        ],
        "xadd32",
    );
    let (old, add) = (&both.result, &both.operands[1]);
    let zero = format!("(uint32_t)({old} + {add}) == 0");
    let carry = format!("uaddo32({old}, {add}) != 0");
    assert!(both.text.contains(&zero), "{zero}\n{}", both.text);
    assert!(both.text.contains(&carry), "{carry}\n{}", both.text);
    let above = Atomic::in_code(
        &[
            0xf0, 0x0f, 0xc1, 0x11, // ASM: lock xadd [rcx],edx
            0x76, 0x03, // ASM: jbe 0x140001009
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ],
        "xadd32",
    );
    let (old, add) = (&above.result, &above.operands[1]);
    let (sum, carry) = (
        format!("(uint32_t)({old} + {add})"),
        format!("uaddo32({old}, {add})"),
    );
    let holds = format!("{carry} != 0 || {sum} == 0");
    let fails = format!("{carry} == 0 && {sum} != 0");
    let test = above
        .test
        .replace("((uaddo", "(uaddo")
        .replace("0)) {", "0) {");
    let known = [holds, fails].map(|c| format!("if ({c}) {{"));
    assert!(known.contains(&test), "{known:?}\n{}", above.text);
}

/// An atomic of a byte or a word leaves the rest of the register it loads as
/// it was.
#[test]
fn a_narrow_atomic_keeps_the_rest_of_its_register() {
    let forms: [(&str, &[u8], &str, &str, &str); 5] = [
        // ASM: lock xadd [rcx],al
        ("xadd8", &[0xf0, 0x0f, 0xc0, 0x01], "0x1200", "0xff", ""),
        // ASM: lock xadd [rcx],ah
        ("xadd8", &[0xf0, 0x0f, 0xc0, 0x21], "0x34", "0xff", " << 8"),
        // ASM: lock xadd [rcx],ax
        (
            "xadd16",
            &[0xf0, 0x66, 0x0f, 0xc1, 0x01],
            "0x56780000",
            "0xffff",
            "",
        ),
        // ASM: lock cmpxchg [rcx],dl
        ("cmpxchg8", &[0xf0, 0x0f, 0xb0, 0x11], "0x1200", "0xff", ""),
        // ASM: lock cmpxchg [rcx],dx
        (
            "cmpxchg16",
            &[0xf0, 0x66, 0x0f, 0xb1, 0x11],
            "0x56780000",
            "0xffff",
            "",
        ),
    ];
    for (name, exchange, kept, field, shift) in forms {
        let mov: &[u8] = if name.ends_with("16") {
            &[0xb8, 0x34, 0x12, 0x78, 0x56] // ASM: mov eax,0x56781234
        } else {
            &[0xb8, 0x34, 0x12, 0x00, 0x00] // ASM: mov eax,0x1234
        };
        let atomic = Atomic::in_code(&[mov, exchange, &[0xc3]].concat(), name);
        let old = &atomic.result;
        let part = if shift.is_empty() {
            format!("({old} & {field})")
        } else {
            format!("(({old} & {field}){shift})")
        };
        let known = [
            format!("return {part} | {kept};"),
            format!("return {kept} | {part};"),
        ];
        assert_ne!(old, "rax", "{}", atomic.text);
        assert!(
            known.iter().any(|k| *k == atomic.test),
            "{known:?}\n{}",
            atomic.text
        );
    }
}

/// The success of a `cmpxchg` compares what it returned with the value
/// loaded before it, where nothing reads that value later, and the value
/// stored counts on from the same load.
#[test]
fn a_cmpxchg_result_is_compared_with_the_value_loaded_before() {
    let exchange = Atomic::in_code(
        &[
            0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
            0x48, 0x8d, 0x50, 0x01, // ASM: lea rdx,[rax+1]
            0xf0, 0x48, 0x0f, 0xb1, 0x11, // ASM: lock cmpxchg [rcx],rdx
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0xc3, // ASM: ret
        ],
        "cmpxchg64",
    );
    let (old, expected) = (&exchange.result, &exchange.operands[1]);
    exchange.copies_before(expected, "*(uint64_t*)a1");
    assert_eq!(exchange.operands[2], format!("{expected} + 1"));
    assert_eq!(exchange.test, format!("return {old} == {expected};"));
}

/// So does it where the register that held the loaded value is read later.
#[test]
fn a_cmpxchg_result_read_later_is_not_compared_with_itself() {
    let exchange = Atomic::in_code(
        &[
            0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
            0x48, 0x8d, 0x50, 0x01, // ASM: lea rdx,[rax+1]
            0xf0, 0x48, 0x0f, 0xb1, 0x11, // ASM: lock cmpxchg [rcx],rdx
            0x74, 0x03, // ASM: je 0x140001011
            0x48, 0x01, 0xc0, // ASM: add rax,rax
            0xc3, // ASM: ret
        ],
        "cmpxchg64",
    );
    let (old, expected) = (&exchange.result, &exchange.operands[1]);
    exchange.copies_before(expected, "*(uint64_t*)a1");
    assert_eq!(exchange.operands[2], format!("{expected} + 1"));
    exchange.branches_on(
        &format!("{old} == {expected}"),
        &format!("{old} != {expected}"),
    );
}

/// The expected value stays the one `rax` held where the register it was
/// copied from is written out before the exchange.
#[test]
fn a_cmpxchg_expected_value_outlives_the_register_it_was_copied_from() {
    let exchange = Atomic::in_code(
        &[
            0x48, 0x89, 0xd8, // ASM: mov rax,rbx
            0x48, 0x8b, 0x1f, // ASM: mov rbx,[rdi]
            0xf0, 0x48, 0x0f, 0xb1, 0x11, // ASM: lock cmpxchg [rcx],rdx
            0x75, 0x03, // ASM: jne 0x140001010
            0x48, 0x01, 0xd8, // ASM: add rax,rbx
            0x48, 0x01, 0xd8, // ASM: add rax,rbx
            0xc3, // ASM: ret
        ],
        "cmpxchg64",
    );
    let (old, expected) = (&exchange.result, &exchange.operands[1]);
    exchange.copies_before(expected, "rbx");
    assert_eq!(exchange.operands[2], "a2", "{}", exchange.text);
    exchange.branches_on(
        &format!("{old} == {expected}"),
        &format!("{old} != {expected}"),
    );
}

/// The carry of a locked addition reads its operand as it was loaded before
/// the atomic, and the old value as the result less that operand.
#[test]
fn a_locked_add_carry_reads_the_operand_loaded_before() {
    let add = Atomic::in_code(
        &[
            0x8b, 0x02, // ASM: mov eax,[rdx]
            0xf0, 0x01, 0x01, // ASM: lock add [rcx],eax
            0x72, 0x03, // ASM: jb 0x14000100a
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ],
        "atomic_add32",
    );
    let (sum, operand) = (&add.result, &add.operands[1]);
    add.copies_before(operand, "*(uint32_t*)a2");
    let carry = format!("uaddo32({sum} - {operand}, {operand})");
    add.branches_on(&format!("{carry} != 0"), &format!("{carry} == 0"));
}

/// A locked decrement tested for zero needs no copy: its own result says it.
#[test]
fn a_locked_decrement_tests_its_result() {
    let mut dec = Atomic::in_code(
        &[
            0xf0, 0xff, 0x49, 0x08, // ASM: lock dec dword [rcx+8]
            0x75, 0x03, // ASM: jne 0x140001009
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ],
        "atomic_sub32",
    );
    assert_eq!(dec.operands[1], "1", "{}", dec.text);
    dec.test = dec.test.replace("(uint32_t)", "");
    let new = &dec.result;
    dec.branches_on(&format!("{new} == 0"), &format!("{new} != 0"));
}

/// The carry of a locked `bts` is the bit read before the store.
#[test]
fn a_locked_bit_set_tests_the_bit_read_before_its_store() {
    let text = lifted(
        &program64(&[
            0xf0, 0x0f, 0xba, 0x29, 0x03, // ASM: lock bts dword [rcx],3
            0x72, 0x03, // ASM: jb 0x14000100a
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    let (before, after) = text.split_once("|= 8;").unwrap_or_default();
    let test = after.lines().find(|l| l.contains("if (")).unwrap_or("");
    let bit = test
        .trim()
        .trim_start_matches("if (")
        .split_whitespace()
        .next()
        .unwrap_or_default();
    let known = ["!=", "=="].map(|rel| format!("if ({bit} {rel} 0) {{"));
    assert!(known.contains(&test.trim().to_owned()), "{text}");
    let read = before
        .lines()
        .find(|l| l.contains(&format!("{bit} = ")))
        .unwrap_or("");
    assert!(read.contains("*(uint32_t*)a1 >> 3"), "{text}");
}

/// Checks the first block of an x64 function against the emulator.
///
/// # Arguments
///
/// * `code` - The function's code.
/// * `seed` - The starting state's seed.
///
/// # Panics
///
/// When the block is not checked, or the two disagree.
fn agreed(code: &[u8], seed: u64) -> Verified {
    let p = program64(code);
    let v = verify(&p, &Analysis::compute(&p), &[0x1_4000_1000], seed);
    assert!(v.checked >= 1, "seed {seed}: {}", verify_tsv(&v));
    assert!(v.mismatches.is_empty(), "seed {seed}: {}", verify_tsv(&v));
    assert_eq!(v.undecided, 0, "seed {seed}: {}", verify_tsv(&v));
    v
}

/// The register, the slot and the branch an `xadd` leaves agree with the
/// emulator at each width, for each condition the check reads.
#[test]
fn an_xadd_of_a_slot_agrees_with_the_emulator() {
    let forms: [&[u8]; 4] = [
        &[
            0x88, 0x54, 0x24, 0x18, // ASM: mov [rsp+0x18],dl
            0x0f, 0xc0, 0x44, 0x24, 0x18, // ASM: xadd [rsp+0x18],al
        ],
        &[
            0x66, 0x89, 0x54, 0x24, 0x18, // ASM: mov [rsp+0x18],dx
            0x66, 0x0f, 0xc1, 0x44, 0x24, 0x18, // ASM: xadd [rsp+0x18],ax
        ],
        &[
            0x89, 0x54, 0x24, 0x18, // ASM: mov [rsp+0x18],edx
            0x0f, 0xc1, 0x44, 0x24, 0x18, // ASM: xadd [rsp+0x18],eax
        ],
        &[
            0x48, 0x89, 0x54, 0x24, 0x18, // ASM: mov [rsp+0x18],rdx
            0x48, 0x0f, 0xc1, 0x44, 0x24, 0x18, // ASM: xadd [rsp+0x18],rax
        ],
    ];
    for form in forms {
        for jcc in [
            0x70, // ASM: jo +3
            0x72, // ASM: jb +3
            0x74, // ASM: je +3
            0x78, // ASM: js +3
            0x7c, // ASM: jl +3
        ] {
            let tail: &[u8] = &[jcc, 0x03, 0x31, 0xc0, 0xc3, 0xc3]; // ASM: jcc +3; xor eax,eax; ret; ret
            let code = [form, tail].concat();
            for seed in 1..=16 {
                let v = agreed(&code, seed);
                for fact in [Fact::Slot, Fact::Branch] {
                    let compared = v.facts.get(&fact).map_or(0, |t| t.compared);
                    assert!(compared >= 1, "{fact:?} {jcc:#x}: {}", verify_tsv(&v));
                }
                let unread = v.facts.get(&Fact::Register).map_or(1, |t| t.unreadable);
                assert_eq!(unread, 0, "{jcc:#x}: {}", verify_tsv(&v));
            }
        }
    }
}

/// An `xadd` through a pointer names the memory the emulator changes. The
/// check sets its values aside, as those of any store that reads what it
/// overwrites.
#[test]
fn an_xadd_through_a_pointer_agrees_with_the_emulator() {
    let code: &[u8] = &[
        0x0f, 0xc1, 0x01, // ASM: xadd [rcx],eax
        0x72, 0x03, // ASM: jb 0x140001008
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
        0xc3, // ASM: ret
    ];
    for seed in 1..=16 {
        let v = agreed(code, seed);
        let stores = v.facts.get(&Fact::Store).map_or(0, |t| t.store_loads);
        assert_eq!(stores, 1, "seed {seed}: {}", verify_tsv(&v));
    }
}
