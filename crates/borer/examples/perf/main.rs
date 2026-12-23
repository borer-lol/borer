//! Performance scenarios: what borer's paths cost, each runnable alone.
//!
//! `python scripts/run/perf.py` builds this example and drives it; it alone
//! says whether a change is faster or slower. By hand:
//!
//! ```text
//! perf list                          every scenario, with its sizes
//! perf run <name> <rounds> [counts]  one row per size
//! perf why <name> <rounds>           the engine's own phase marks and step
//!                                    totals (`BORER_TIMING` set) for the
//!                                    measured part at its largest size
//! ```
//!
//! # Adding a scenario
//!
//! Add one `scenario(...)` to its area in [`table`]: a name `area/case`, a
//! line saying what it is, its sizes, a setup that builds the input of a size
//! and is not timed, the body that is, and what to hash of its answer. A new
//! shape of program is a function in [`programs`]. Sizes double or quadruple,
//! so the script can tell a line from a square.
//!
//! # What a row holds
//!
//! Every size runs once untimed, which builds what the process keeps for
//! good, then in rounds, each on a fresh setup. With `counts`, one more run
//! counts allocations, so the timed ones never pay for the counting. The
//! answer of every run must hash alike.
//!
//! Real binaries come from [`real::BINARIES`] alone.

#![expect(clippy::print_stdout, reason = "it reports on stdout")]
#![expect(
    clippy::expect_used,
    clippy::missing_panics_doc,
    reason = "a scenario whose input does not build has nothing to time"
)]

use std::process::ExitCode;

#[path = "../../../borer-engine/tests/common/clock.rs"]
mod clock;
#[path = "../../../borer-engine/tests/common/counting.rs"]
mod counting;
#[path = "../../../borer-engine/tests/common/dwarf_unit.rs"]
mod dwarf_unit;
#[path = "../../../borer-engine/tests/common/elfgen.rs"]
#[expect(dead_code, reason = "the scenarios need two kinds of section")]
mod elfgen;
#[path = "../../../borer-engine/tests/common/machogen.rs"]
#[expect(dead_code, reason = "the scenarios bind no import")]
mod machogen;
#[path = "../../../borer-engine/tests/common/pegen.rs"]
mod pegen;
#[path = "../../../borer-engine/tests/common/rtti.rs"]
#[expect(dead_code, reason = "the scenarios use one spread of bases")]
mod rtti;
#[path = "../../../borer-engine/tests/common/shapes.rs"]
mod shapes;

mod measure;
mod programs;
mod real;
mod table;

/// The allocator the shipped binary uses, counted in the rounds that ask.
#[global_allocator]
static ALLOCATOR: counting::Counting<mimalloc::MiMalloc> = counting::Counting(mimalloc::MiMalloc);

/// Runs one command.
///
/// # Arguments
///
/// * `args` - The command line after the program's name.
///
/// # Errors
///
/// When the command does not read, names no scenario, or an answer changed
/// between two runs.
fn command(args: &[&str]) -> Result<(), String> {
    let all = table::all();
    let find = |name: &str| {
        all.iter()
            .find(|s| s.name == name)
            .ok_or_else(|| format!("no scenario is called {name}"))
    };
    let rounds = |n: &str| match n.parse::<usize>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(format!("rounds must be a number above 0, not {n}")),
    };
    match args {
        ["list"] => {
            println!("# scenario\tunit\tsizes\twhat");
            for s in &all {
                println!(
                    "{}\t{}\t{:?}\t{}",
                    s.name,
                    s.sizes.unit(),
                    s.sizes.each(),
                    s.what
                );
            }
        }
        ["run", name, n] => find(name)?.run(rounds(n)?, false)?,
        ["run", name, n, "counts"] => find(name)?.run(rounds(n)?, true)?,
        ["why", name, n] => find(name)?.why(rounds(n)?)?,
        _ => {
            return Err(
                "usage: perf list | run <name> <rounds> [counts] | why <name> <rounds>".to_owned(),
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    counting::count(false);
    borer_live::run_at_full_speed();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match command(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("perf: {why}");
            ExitCode::FAILURE
        }
    }
}
