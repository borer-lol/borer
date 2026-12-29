//! Text passes over hostile decompiled text stay bounded.

use super::{assert_scales, serial, timed};
use borer_engine::analysis::decompile::cleanup;

/// Six times as many nested loops write about 36 times as many spaces.
/// Scanning each inner body for every outer loop cost a further factor
/// of six.
#[test]
fn nested_loops_scale_with_their_indented_text() {
    let _serial = serial();
    assert_scales("nested do loops", 140, 6, 72, |n| {
        let mut text = String::new();
        for i in 0..n {
            text.push_str(&"  ".repeat(i));
            text.push_str("do {\n");
        }
        text.push_str(&"  ".repeat(n));
        text.push_str("sub_1();\n");
        for i in (0..n).rev() {
            text.push_str(&"  ".repeat(i));
            text.push_str("} while (a1);\n");
        }
        let (out, took) = timed(|| cleanup(&text));
        assert_eq!(out, text);
        took
    });
}

/// A run of distinct values used to compare each value with every
/// preceding one while looking for assignments to chain.
#[test]
fn distinct_assignments_scale_with_the_run() {
    let _serial = serial();
    assert_scales("distinct assignments", 2500, 16, 48, |n| {
        let text: String = (0..n).map(|k| format!("g{k} = a1 * {k};\n")).collect();
        let (out, took) = timed(|| cleanup(&text));
        assert_eq!(out, text);
        took
    });
}

/// Polishes a function's text, requiring it to take under two seconds.
///
/// # Arguments
///
/// * `text` - The function's text.
///
/// # Returns
///
/// The polished text.
///
/// # Panics
///
/// When the polish takes two seconds or more.
fn polished_quickly(text: &str) -> String {
    #[expect(
        clippy::disallowed_methods,
        reason = "the test bounds the time a hostile text takes"
    )]
    let started = std::time::Instant::now();
    let out = polished(text);
    let took = started.elapsed();
    assert!(
        took < std::time::Duration::from_secs(2),
        "the polish took {took:?}"
    );
    out
}

/// Polishes a function's text.
///
/// # Arguments
///
/// * `text` - The function's text.
///
/// # Returns
///
/// The polished text.
fn polished(text: &str) -> String {
    borer_engine::analysis::decompile::polish(text, 64, &borer_engine::pack::Packs::default())
}

/// Returns a guarded loop whose inits after `var1 = a1;` are `chain`,
/// testing `last`.
///
/// # Arguments
///
/// * `chain` - The init lines.
/// * `last` - The variable the loop tests.
fn guarded(chain: &str, last: &str) -> String {
    format!(
        "uint64_t f(uint64_t a1)\n{{\n  uint64_t var1;\n  if (a1 != 0) {{\n    var1 = a1;\n{chain}    do {{\n      sub_1();\n    }} while ({last} != 0);\n  }}\n  return 0;\n}}\n"
    )
}

/// A guarded loop whose inits each square the one before decides nothing
/// in bounded time: the run is past its cap.
#[test]
fn a_chain_of_squared_inits_is_refused_quickly() {
    let _serial = serial();
    let chain: String = (2..=40)
        .map(|n| format!("    var{n} = var{} * var{};\n", n - 1, n - 1))
        .collect();
    assert!(polished_quickly(&guarded(&chain, "var40")).contains("do {"));
}

/// A run just under the cap whose every init reads the one before twice,
/// widened, finishes fast: a widened sum is one atom, not a copy of the
/// form it widens.
#[test]
fn a_chain_of_widened_inits_is_decided_quickly() {
    let _serial = serial();
    let chain: String = (2..=15)
        .map(|n| {
            let w = format!("(uint64_t)(uint32_t)(var{} + 1)", n - 1);
            format!("    var{n} = {w} + {w};\n")
        })
        .collect();
    assert!(polished_quickly(&guarded(&chain, "var15")).contains("do {"));
}

/// A local whose only assignment indexes itself polishes without the
/// follow of its assignments overflowing.
#[test]
fn a_self_indexed_local_polishes() {
    let _serial = serial();
    let text = "// signature: void f(uint64_t a1)\nuint64_t local_10, local_20, local_28;\n\nlocal_20 = ((uint64_t*)local_20)[local_28];\nlocal_10 = local_20;\ng(local_10);\n";
    assert!(polished_quickly(text).contains("g(local_10);"));
}

/// A chain of 1500 local copies written against the order the locals
/// are declared in types each local once, not once per link.
#[test]
fn a_long_reverse_copy_chain_polishes() {
    const LINKS: u64 = 1500;
    let _serial = serial();
    let name = |k: u64| format!("local_{:x}", 8 * (k + 1));
    let declared: Vec<String> = (0..LINKS).map(name).collect();
    let copies: Vec<String> = (0..LINKS - 1)
        .rev()
        .map(|k| format!("{} = {};\n", name(k), name(k + 1)))
        .collect();
    let text = format!(
        "// signature: void f(char *a1)\nuint64_t {};\n\n{} = strdup(a1);\n{}g({});\n",
        declared.join(", "),
        name(LINKS - 1),
        copies.concat(),
        name(0)
    );
    let out = polished_quickly(&text);
    assert!(out.contains(&format!("char* {};", name(0))), "{out}");
}

/// A chain of 1500 copies polishes in time when each link is also copied
/// from a local whose address is taken, which holds no type to pass on.
#[test]
fn a_chain_also_copied_from_a_ruled_out_local_polishes() {
    const LINKS: u64 = 1500;
    let _serial = serial();
    let name = |k: u64| format!("local_{:x}", 8 * (k + 2));
    let untyped = "local_8";
    let declared: Vec<String> = (0..LINKS).map(name).collect();
    let copies: Vec<String> = (0..LINKS - 1)
        .map(|k| {
            format!(
                "  {} = {};\n  {} = {untyped};\n",
                name(k),
                name(k + 1),
                name(k)
            )
        })
        .collect();
    let text = format!(
        "// signature: void f(char *a1)\nuint64_t {untyped}, {};\n\n{untyped} = g();\nh(&{untyped});\n{} = strdup(a1);\nwhile (a1 != 0) {{\n  {untyped} = g();\n{}}}\ng({});\n",
        declared.join(", "),
        name(LINKS - 1),
        copies.concat(),
        name(0)
    );
    let out = polished_quickly(&text);
    assert!(out.contains(&format!("char* {};", name(0))), "{out}");
}

/// Returns a chain of `links` local copies written against the order
/// the locals are declared in, plus a local declared first that is
/// copied from every link, head first.
///
/// # Arguments
///
/// * `links` - The locals in the chain.
/// * `tail` - Lines after the copies.
fn a_chain_with_a_local_copied_from_each_link(links: u64, tail: &str) -> String {
    let name = |k: u64| format!("local_{:x}", 8 * (k + 2));
    let declared: Vec<String> = (0..links).map(name).collect();
    let copies: String = (0..links - 1)
        .rev()
        .map(|k| format!("{} = {};\n", name(k), name(k + 1)))
        .collect();
    let gathered: String = (0..links)
        .rev()
        .map(|k| format!("local_8 = {};\n", name(k)))
        .collect();
    format!(
        "// signature: void f(char *a1)\nuint64_t local_8, {};\n\n{} = strdup(a1);\n{copies}{gathered}{tail}g(local_8);\ng({});\n",
        declared.join(", "),
        name(links - 1),
        name(0)
    )
}

/// A local copied from every link of a chain holds the polish's heap to
/// the size of the text: each copy is one edge of the copy graph.
#[test]
fn a_local_copied_from_each_link_of_a_chain_holds_little_heap() {
    let _serial = serial();
    polish_grows_linearly(1500, polished_quickly, |links| {
        a_chain_with_a_local_copied_from_each_link(links, "")
    });
}

/// Polishes a text built at `size` and at twice that, requiring the
/// polish's peak heap to grow at most threefold.
///
/// # Arguments
///
/// * `size` - The smaller size.
/// * `polish` - Polishes a text: [`polished_quickly`], or [`polished`]
///   where a pass outside the one tested is slow on the text.
/// * `build` - Builds the text of a size.
///
/// # Panics
///
/// When the heap grows more, or `polish` panics.
fn polish_grows_linearly(size: u64, polish: fn(&str) -> String, build: impl Fn(u64) -> String) {
    let [short, long] =
        [size, 2 * size].map(|n| super::comparable(|| build(n), |text| polish(text)).2);
    assert!(
        long < 3 * short,
        "{short} bytes at {size}, {long} at twice that"
    );
}

/// A local copied from every link of a chain but ruled out by a later
/// line holds the polish's heap to the size of the text.
#[test]
fn a_ruled_out_local_copied_from_each_link_holds_little_heap() {
    let _serial = serial();
    polish_grows_linearly(1500, polished_quickly, |links| {
        a_chain_with_a_local_copied_from_each_link(links, "local_8 = strlen(a1);\n")
    });
}

/// One chain write naming 2m locals, half of them with their address
/// taken, records a link per local, not one per pair.
///
/// This pass and others read the long line once per local, so the
/// polish is not timed.
#[test]
fn a_long_chain_write_holds_little_heap() {
    let _serial = serial();
    polish_grows_linearly(1000, polished, |m| {
        let names: Vec<String> = (0..2 * m).map(stack_local).collect();
        let taken: String = (0..m)
            .map(|k| format!("h(&{});\n", stack_local(k)))
            .collect();
        let read: String = (m..2 * m)
            .map(|k| format!("g({});\n", stack_local(k)))
            .collect();
        format!(
            "// signature: void f(uint64_t a1)\nuint64_t {};\n\n{} = a1;\n{taken}{read}",
            names.join(", "),
            names.join(" = ")
        )
    });
}

/// A chain of untyped copies from an unknown call is grouped once.
#[test]
fn a_long_untyped_chain_holds_little_heap() {
    let _serial = serial();
    polish_grows_linearly(5000, polished_quickly, |links| {
        let names: Vec<String> = (0..links).map(stack_local).collect();
        let copies: String = (names.windows(2))
            .map(|pair| format!("{} = {};\n", pair[0], pair[1]))
            .collect();
        format!(
            "// signature: void f(uint64_t a1)\nuint64_t {};\n\n{} = g();\n{copies}g(local_8);\n",
            names.join(", "),
            stack_local(links - 1)
        )
    });
}

/// Slots of one run each read at an index hold heap by their count.
///
/// Each starts an array up to the end of the run, and each array held the
/// names of all its slots, four times the heap for twice the slots. The
/// deepest slot's name sorts first, so each slot is spelled through that one
/// array alone and the text grows with the slots.
#[test]
fn arrays_of_one_run_of_slots_hold_little_heap() {
    /// The index of the deepest slot, `local_10000`.
    const DEEPEST: u64 = 0x1_0000 / 8 - 1;
    let _serial = serial();
    let in_arrays = |text: &str| {
        let out = polished(text);
        assert!(out.contains("\nuint64_t local_10000["), "{out}");
        out
    };
    polish_grows_linearly(256, in_arrays, |slots| {
        let names: Vec<String> = (0..slots).map(|k| stack_local(DEEPEST - k)).collect();
        let reads: String = (names.iter())
            .map(|name| format!("g(&{name} + a1);\n"))
            .collect();
        format!(
            "// signature: void f(uint64_t a1)\nuint64_t {};\n\n{reads}",
            names.join(", ")
        )
    });
}

/// Returns the name of the `k`th stack local, eight bytes apart.
///
/// # Arguments
///
/// * `k` - The local's index, from 0.
fn stack_local(k: u64) -> String {
    format!("local_{:x}", 8 * (k + 1))
}
