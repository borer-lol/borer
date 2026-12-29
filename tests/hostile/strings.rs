//! A string filter that a long run nearly matches at every character is
//! answered in time linear in the run.

use std::time::Duration;

use borer_engine::analysis::Analysis;
use borer_engine::program::{Arch, Program};
use borer_engine::strings::walk::{StringEncoding, WALK_MIN, string_rows};

use super::{assert_scales, serial, timed};

/// Returns the time to filter one run of `a` by `held` of them and a `b`,
/// which is nowhere in it, after a filter that is there.
///
/// # Arguments
///
/// * `encoding` - How the run is spelled.
/// * `a` - One `a` of it.
/// * `held` - How many `a` the filter starts with; the run is 16,384 times
///   as long.
fn filtered(encoding: StringEncoding, a: &[u8], held: usize) -> Duration {
    let run = a.repeat(held << 14);
    let p = Program::raw(run, Arch::X86_64, 0, None, Vec::new());
    let analysis = Analysis::default();
    let matches = |filter: &str| {
        string_rows(&p, &analysis, encoding, WALK_MIN, Some(filter), 0, 1).total
    };
    let there = "A".repeat(held);
    assert_eq!(matches(&there), 1);
    let nowhere = there + "b";
    let (total, took) = timed(|| matches(&nowhere));
    assert_eq!(total, 0);
    took
}

/// Eight times the run and eight times the filter take about eight times
/// as long, in both spellings, where comparing the whole filter at every
/// character took sixty-four.
#[test]
fn a_filter_a_run_nearly_matches_everywhere_is_linear() {
    let _serial = serial();
    for (what, encoding, a) in [
        ("ascii filter", StringEncoding::Ascii, &b"a"[..]),
        ("utf-16 filter", StringEncoding::Utf16, &b"a\0"[..]),
    ] {
        assert_scales(what, 32, 8, 16, |held| filtered(encoding, a, held));
    }
}
