//! Conditions after an atomic: each reads the value the atomic returned, not
//! the memory it changed or the register it replaced.

use crate::values::overlaps::lifted;
use crate::{program32, program64};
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
    /// The lines after it from the first `if` or `return` on, trimmed.
    after: Vec<String>,
}

/// Checks that the first of `lines` branches on `holds` and runs `arm` where
/// it holds.
///
/// # Arguments
///
/// * `lines` - The lines from an `if` on, trimmed.
/// * `holds` - The condition `arm` runs under.
/// * `fails` - Its negation, which the text may branch on instead.
/// * `arm` - The first statement of that side, which the other lacks.
///
/// # Panics
///
/// When the branch tests anything else, or runs `arm` on the other side.
fn runs_under(lines: &[String], holds: &str, fails: &str, arm: &str) {
    let test = lines.first().map_or_default(String::as_str);
    let first = lines.iter().skip(1).find(|l| !l.ends_with(':'));
    let want = if first.is_some_and(|l| l == arm) {
        holds
    } else {
        fails
    };
    assert!(
        test == format!("if ({want}) {{") || test == format!("if (({want})) {{"),
        "{arm} under {holds}\n{lines:#?}"
    );
    assert!(lines.iter().any(|l| l == arm), "{arm}\n{lines:#?}");
}

/// Returns the lines of a text from the first `if` or `return` on, trimmed.
///
/// # Arguments
///
/// * `text` - The text.
fn from_branch(text: &str) -> Vec<String> {
    text.lines()
        .map(str::trim)
        .skip_while(|l| !l.starts_with("if (") && !l.starts_with("return "))
        .map(str::to_owned)
        .collect()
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
        let after = from_branch(rest);
        Self {
            result: result.to_owned(),
            operands: operands.split(", ").map(str::to_owned).collect(),
            after,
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

    /// Returns the first `if` or `return` after the atomic, whole.
    fn test(&self) -> &str {
        self.after.first().map_or_default(String::as_str)
    }

    /// Checks that the text copies `value` into `copy` before the atomic, and
    /// before it assigns `source`, the variable `value` reads.
    ///
    /// # Arguments
    ///
    /// * `copy` - The variable.
    /// * `value` - What it copies.
    /// * `source` - The variable whose next value the copy must not take, or
    ///   the atomic's own result.
    ///
    /// # Panics
    ///
    /// When it does not.
    fn copies_before(&self, copy: &str, value: &str, source: &str) {
        let line = format!("{copy} = {value};");
        let (before, after) = self.text.split_once(&line).unwrap_or_default();
        let assigned = format!("{source} = ");
        let exchange = format!("{} = ", self.result);
        assert_ne!(copy, self.result, "{}", self.text);
        assert!(
            after.contains(&assigned) && after.contains(&exchange),
            "{line}\n{}",
            self.text
        );
        assert!(
            source == self.result || !before.contains(&assigned),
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
    let xadd = Atomic::of(text, "xadd32");
    runs_under(&xadd.after, "eax != 1", "eax == 1", "return 1;");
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
    xadd.copies_before(add, old, old);
    let sum = format!("(uint32_t)({old} + {add})");
    let (zero, other) = (format!("{sum} == 0"), format!("{sum} != 0"));
    runs_under(&xadd.after, &zero, &other, "return 0;");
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
    xadd.copies_before(add, "rbx", "rbx");
    runs_under(
        &xadd.after,
        &format!("{old} + {add} != 0"),
        &format!("{old} + {add} == 0"),
        &format!("{old} += rbx;"),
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
        assert_eq!(xadd.test(), want, "{}", xadd.text);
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
        assert_eq!(xadd.test(), zero, "{}", xadd.text);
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
            assert_eq!(other.test(), want, "{}", other.text);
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
    runs_under(
        &above.after,
        &format!("{carry} != 0 || {sum} == 0"),
        &format!("{carry} == 0 && {sum} != 0"),
        "return 1;",
    );
}

/// An atomic of a byte or a word leaves the rest of the register it loads as
/// it was, which the whole register stored after it shows.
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
    let store: &[u8] = &[0x41, 0x89, 0x00]; // ASM: mov [r8],eax
    for (name, exchange, kept, field, shift) in forms {
        let mov: &[u8] = if name.ends_with("16") {
            &[0xb8, 0x34, 0x12, 0x78, 0x56] // ASM: mov eax,0x56781234
        } else {
            &[0xb8, 0x34, 0x12, 0x00, 0x00] // ASM: mov eax,0x1234
        };
        let atomic = Atomic::in_code(&[mov, exchange, store, &[0xc3]].concat(), name);
        let old = &atomic.result;
        let part = if shift.is_empty() {
            format!("({old} & {field})")
        } else {
            format!("(({old} & {field}){shift})")
        };
        let known = [
            format!("*(uint32_t*)a3 = {part} | {kept};"),
            format!("*(uint32_t*)a3 = {kept} | {part};"),
        ];
        assert_ne!(old, "rax", "{}", atomic.text);
        assert!(
            known.iter().any(|k| atomic.text.contains(k)),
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
    exchange.copies_before(expected, "*(uint64_t*)a1", old);
    assert_eq!(exchange.operands[2], format!("{expected} + 1"));
    assert_eq!(exchange.test(), format!("return {old} == {expected};"));
}

/// So does it where the register that held the loaded value is read later.
#[test]
fn a_cmpxchg_result_read_later_is_not_compared_with_itself() {
    let exchange = Atomic::in_code(
        &[
            0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
            0x48, 0x8d, 0x50, 0x01, // ASM: lea rdx,[rax+1]
            0xf0, 0x48, 0x0f, 0xb1, 0x11, // ASM: lock cmpxchg [rcx],rdx
            0x74, 0x04, // ASM: je 0x140001012
            0x48, 0x83, 0xc0, 0x05, // ASM: add rax,5
            0xc3, // ASM: ret
        ],
        "cmpxchg64",
    );
    let (old, expected) = (&exchange.result, &exchange.operands[1]);
    exchange.copies_before(expected, "*(uint64_t*)a1", old);
    assert_eq!(exchange.operands[2], format!("{expected} + 1"));
    runs_under(
        &exchange.after,
        &format!("{old} != {expected}"),
        &format!("{old} == {expected}"),
        &format!("{old} += 5;"),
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
    exchange.copies_before(expected, "rbx", "rbx");
    assert_eq!(exchange.operands[2], "a2", "{}", exchange.text);
    runs_under(
        &exchange.after,
        &format!("{old} == {expected}"),
        &format!("{old} != {expected}"),
        &format!("{old} += rbx;"),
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
    add.copies_before(operand, "*(uint32_t*)a2", sum);
    let carry = format!("uaddo32({sum} - {operand}, {operand})");
    let (carried, clear) = (format!("{carry} != 0"), format!("{carry} == 0"));
    runs_under(&add.after, &carried, &clear, "return 1;");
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
    dec.after[0] = dec.after[0].replace("(uint32_t)", "");
    let (held, freed) = (
        format!("{} != 0", dec.result),
        format!("{} == 0", dec.result),
    );
    runs_under(&dec.after, &held, &freed, "return 1;");
}

/// A locked `bts`, `btr` or `btc` is one atomic of its bit, and the carry
/// after it is that bit of the old value the atomic returned.
#[test]
fn a_locked_bit_change_tests_the_old_value_its_atomic_returned() {
    for (form, name, operand) in [
        (0x29, "atomic_fetch_or32", "8"), // ASM: lock bts dword [rcx],3
        (0x31, "atomic_fetch_and32", "0xfffffff7"), // ASM: lock btr dword [rcx],3
        (0x39, "atomic_fetch_xor32", "8"), // ASM: lock btc dword [rcx],3
    ] {
        let change = Atomic::in_code(
            &[
                0xf0, 0x0f, 0xba, form, 0x03, // ASM: the locked change
                0x72, 0x03, // ASM: jb 0x14000100a
                0x31, 0xc0, // ASM: xor eax,eax
                0xc3, // ASM: ret
                0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
                0xc3, // ASM: ret
            ],
            name,
        );
        let (text, old) = (&change.text, &change.result);
        assert_eq!(change.operands, ["*(uint32_t*)a1", operand], "{text}");
        assert_eq!(text.matches("*(uint32_t*)a1").count(), 1, "{text}");
        let bit = if change.test().contains(" & 8") {
            format!("({old} & 8)")
        } else {
            format!("(({old} >> 3) & 1)")
        };
        let (set, clear) = (format!("{bit} != 0"), format!("{bit} == 0"));
        runs_under(&change.after, &set, &clear, "return 1;");
    }
}

/// A locked bit change by a register index reaches the word the index lies
/// in, at each width, and reads an index loaded from memory once.
#[test]
fn a_locked_bit_changed_by_index_reaches_past_its_operand() {
    let forms: [(&[u8], &str, [&str; 4]); 5] = [
        (
            &[0xf0, 0x0f, 0xab, 0x01],
            "atomic_or32(",
            [">> 5", "uint32_t", "1 << ", "0x1f"],
        ), // ASM: lock bts [rcx],eax
        (
            &[0xf0, 0x0f, 0xb3, 0x01],
            "atomic_and32(",
            [">> 5", "uint32_t", "1 << ", "0x1f"],
        ), // ASM: lock btr [rcx],eax
        (
            &[0xf0, 0x0f, 0xbb, 0x01],
            "atomic_xor32(",
            [">> 5", "uint32_t", "1 << ", "0x1f"],
        ), // ASM: lock btc [rcx],eax
        (
            &[0x66, 0xf0, 0x0f, 0xab, 0x01],
            "atomic_or16(",
            [">> 4", "uint16_t", " << ", "0xf"],
        ), // ASM: lock bts [rcx],ax
        (
            &[0xf0, 0x48, 0x0f, 0xab, 0x01],
            "atomic_or64(",
            [">> 6", "uint64_t", " << ", "0x3f"],
        ), // ASM: lock bts [rcx],rax
    ];
    for (form, name, [shift, ty, one, last]) in forms {
        let code = [
            &[0x48, 0x8b, 0x02][..], // ASM: mov rax,[rdx]
            form,                    // ASM: the locked change
            &[0x31, 0xc0, 0xc3],     // ASM: xor eax,eax; ret
        ]
        .concat();
        let text = lifted(&program64(&code), 0x1_4000_1000);
        let (_, call) = text.split_once(name).unwrap_or_default();
        let (operands, _) = call.split_once(");").unwrap_or_default();
        let (word, bit) = operands.split_once(", ").unwrap_or_default();
        let element = word.starts_with(&format!("(({ty}*)a1)["))
            || word.starts_with("a1[") && text.contains(&format!("{ty} *a1"));
        assert!(element && word.contains(shift), "{text}");
        assert!(bit.contains(one) && bit.contains(last), "{text}");
        assert_eq!(bit.starts_with('~'), name.contains("and"), "{text}");
        assert_eq!(text.matches("*)a2").count(), 1, "{text}");
    }
}

/// A negative bit index reaches back: bit -1 is the last bit of the word
/// before the operand.
#[test]
fn a_locked_bit_set_by_a_negative_index_reaches_back() {
    let code = [
        0xb8, 0xff, 0xff, 0xff, 0xff, // ASM: mov eax,-1
        0xf0, 0x0f, 0xab, 0x01, // ASM: lock bts [rcx],eax
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("atomic_or32(*(uint32_t*)(a1 - 4), 0x80000000);"),
        "{text}"
    );
}

/// A bit test or change leaves the zero flag as it was, so a `je` after it
/// reads the compare before it, and a locked one hands back no old value.
#[test]
fn a_bit_change_leaves_the_zero_flag_to_the_compare_before_it() {
    let locked = [0xf0, 0x0f, 0xba, 0x29, 0x03]; // ASM: lock bts dword [rcx],3
    let test = [0x0f, 0xba, 0x21, 0x03]; // ASM: bt dword [rcx],3
    for change in [&locked[..], &locked[1..], &test] {
        let code = [
            &[0x85, 0xd2][..],                     // ASM: test edx,edx
            change,                                // ASM: the change
            &[0x74, 0x03],                         // ASM: je past the ret
            &[0x31, 0xc0, 0xc3],                   // ASM: xor eax,eax; ret
            &[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3], // ASM: mov eax,1; ret
        ]
        .concat();
        let text = lifted(&program64(&code), 0x1_4000_1000);
        assert!(!text.contains("flags_"), "{text}");
        assert!(
            text.contains("a2 == 0") || text.contains("a2 != 0"),
            "{text}"
        );
        let atomic = text.contains("atomic_or32(*(uint32_t*)a1, 8);");
        assert_eq!(atomic, change == locked, "{text}");
        assert!(!text.contains("tmp_"), "{text}");
    }
}

/// A bit test leaves the overflow flag undefined, so a `jo` after it tests
/// neither the bit nor the compare before it.
#[test]
fn an_overflow_read_after_a_bit_test_stays_undecided() {
    let text = lifted(
        &program64(&[
            0x85, 0xd2, // ASM: test edx,edx
            0x0f, 0xba, 0xe1, 0x03, // ASM: bt ecx,3
            0x70, 0x03, // ASM: jo past the ret
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("FLAGS_UNKNOWN"), "{text}");
    assert!(!text.contains(">> 3"), "{text}");
}

/// A locked `not` is an atomic exclusive or with every bit set, and the
/// branch after it reads the flags from before.
#[test]
fn a_locked_not_flips_every_bit_and_no_flag() {
    let text = lifted(
        &program64(&[
            0x85, 0xd2, // ASM: test edx,edx
            0xf0, 0xf7, 0x11, // ASM: lock not dword [rcx]
            0x74, 0x03, // ASM: je 0x14000100a
            0x31, 0xc0, // ASM: xor eax,eax
            0xc3, // ASM: ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    let (before, after) = text
        .split_once("atomic_xor32(*(uint32_t*)a1, 0xffffffff);")
        .unwrap_or_default();
    assert!(!before.contains("*(uint32_t*)a1"), "{text}");
    runs_under(
        &from_branch(after),
        "(uint32_t)a2 == 0",
        "(uint32_t)a2 != 0",
        "return 1;",
    );
}

/// A locked `neg` stays an instruction: no atomic negates, and a plain store
/// would not say that the read and the write are one step.
#[test]
fn a_locked_neg_stays_an_instruction() {
    let neg = [0xf7, 0x19, 0x31, 0xc0, 0xc3]; // ASM: neg dword [rcx]; xor eax,eax; ret
    let plain = lifted(&program64(&neg), 0x1_4000_1000);
    let locked = lifted(&program64(&[&[0xf0], &neg[..]].concat()), 0x1_4000_1000);
    assert!(plain.contains("*(uint32_t*)a1 = -"), "{plain}");
    assert!(locked.contains("lock neg dword [rcx]"), "{locked}");
    assert!(!locked.contains("*(uint32_t*)a1"), "{locked}");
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
    let forms: [&[u8]; 2] = [
        &[0x0f, 0xc1, 0x01],       // ASM: xadd [rcx],eax
        &[0x48, 0x0f, 0xc1, 0x00], // ASM: xadd [rax],rax
    ];
    for form in forms {
        let tail: &[u8] = &[0x72, 0x03, 0x31, 0xc0, 0xc3, 0xc3]; // ASM: jb +3; xor eax,eax; ret; ret
        let code = [form, tail].concat();
        for seed in 1..=16 {
            let v = agreed(&code, seed);
            let stores = v.facts.get(&Fact::Store).map_or(0, |t| t.store_loads);
            assert_eq!(stores, 1, "seed {seed}: {}", verify_tsv(&v));
        }
    }
}
