//! Runs of a text and of the binary that both stop before they return.

use super::{Arg, Outcome, Script, Shared, Verdict, run_one, shared_for};
use crate::analysis::decompile::signature::printed;
use crate::analysis::{Analysis, Overlay};
use crate::program::{Program, Symbol, SymbolKind};

/// Runs a text of the function at `0x1000` beside the binary on one input.
///
/// # Arguments
///
/// * `p` - The program.
/// * `o` - The names and prototypes in force.
/// * `text` - The text, header first.
/// * `input` - The arguments.
///
/// # Panics
///
/// When the text does not read.
pub(super) fn ran(p: &Program, o: &Overlay, text: &str, input: &[Arg]) -> Outcome {
    ran_as(p, o, text, |_| input.to_vec())
}

/// Runs a text as [`ran`] does, on an input the text may decide.
///
/// # Arguments
///
/// * `p` - The program.
/// * `o` - The names and prototypes in force.
/// * `text` - The text, header first.
/// * `input` - Returns the arguments.
///
/// # Panics
///
/// When the text does not read.
pub(super) fn ran_as(
    p: &Program,
    o: &Overlay,
    text: &str,
    input: impl Fn(&Shared<'_>) -> Vec<Arg>,
) -> Outcome {
    let a = Analysis::compute(p);
    let (_, mut shared) = shared_for(p, &a, o, 0x1000);
    shared.sig = Ok(printed(text, 64).unwrap());
    shared.script = Ok(Script::read(p, &a, o, 0x1000, text).unwrap());
    let input = input(&shared);
    run_one(p, &a, &shared, 0x1000, &input, 1000)
}

/// Two runs that stop at one address agree only where they wrote the same
/// before it.
///
/// The address is the first byte nothing maps, inside a load that starts
/// on the last mapped page too.
///
/// # Panics
///
/// When a stop or a verdict is another.
#[test]
fn two_stopped_runs_agree_only_on_equal_writes() {
    let p = Program::raw_x64(&[
        0xc7, 0x01, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rcx],1
        0x8b, 0x02, 0xc3, // ASM: mov eax,[rdx]; ret
    ]);
    let differs = |stop: &str| {
        Verdict::Unchecked(
            Some(3),
            format!(
                "both stop at {stop}, but a1[0] is 0x02 after the text, 0x01 after the binary; a text may order a store and a load differently"
            ),
        )
    };
    for (stored, from, stop, verdict) in [
        (2, 0x10, "0x10", differs("0x10")),
        (1, 0x10, "0x10", Verdict::Agrees),
        (2, 0x1ffe, "0x2000", differs("0x2000")),
        (1, 0x1ffe, "0x2000", Verdict::Agrees),
    ] {
        let text = format!(
            "// signature: uint32_t f(uint64_t a1, uint64_t a2)\n\n*(uint32_t*)a1 = {stored};\nreturn *(uint32_t*)a2;\n"
        );
        let run = ran(
            &p,
            &Overlay::default(),
            &text,
            &[Arg::Out(4), Arg::Int(from)],
        );
        assert_eq!(run.stop, format!("fault at {stop}"));
        assert_eq!(run.verdict, verdict);
    }
}

/// Two runs that stop at one address after different imports are left
/// unchecked.
///
/// # Panics
///
/// When a stop or a verdict is another.
#[test]
fn two_stopped_runs_agree_only_on_equal_calls() {
    let mut p = Program::raw_x64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,28h
        0xff, 0x15, 0xf6, 0x07, 0x00, 0x00, // ASM: call [0x1800]
        0x8b, 0x04, 0x25, 0x10, 0x00, 0x00, 0x00, // ASM: mov eax,[0x10]
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,28h; ret
    ]);
    for (addr, name) in [(0x1800, "VirtualProtect"), (0x1808, "VirtualFree")] {
        p.symbols.push(Symbol {
            name: format!("kernel32.dll!{name}"),
            addr,
            kind: SymbolKind::Import,
        });
    }
    let differs = Verdict::Unchecked(
        Some(4),
        "both stop at 0x10, but call 1 of an import is VirtualFree in the text, VirtualProtect in the binary; a text may order a store and a load differently".to_owned(),
    );
    for (called, verdict) in [
        ("VirtualProtect", Verdict::Agrees),
        ("VirtualFree", differs),
    ] {
        let text =
            format!("// signature: uint32_t f(void)\n\n{called}();\nreturn *(uint32_t*)0x10;\n");
        let run = ran(&p, &Overlay::default(), &text, &[]);
        assert_eq!(run.stop, "fault at 0x10");
        assert_eq!(run.verdict, verdict);
    }
}
