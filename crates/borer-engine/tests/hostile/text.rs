//! Text passes over hostile decompiled text stay bounded.

use super::serial;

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
    let out =
        borer_engine::analysis::decompile::polish(text, 64, &borer_engine::pack::Packs::default());
    let took = started.elapsed();
    assert!(
        took < std::time::Duration::from_secs(2),
        "the polish took {took:?}"
    );
    out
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

/// A chain decided a link per round of waiting locals polishes in time.
///
/// Each of 1500 locals is also copied from a local whose address is
/// taken, so no copy types it, and each round reads only the link the
/// one before typed.
#[test]
fn a_chain_decided_a_link_per_round_polishes() {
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
fn a_chain_with_a_local_copied_from_each_link(links: u64) -> String {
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
        "// signature: void f(char *a1)\nuint64_t local_8, {};\n\n{} = strdup(a1);\n{copies}{gathered}g(local_8);\ng({});\n",
        declared.join(", "),
        name(links - 1),
        name(0)
    )
}

/// A local copied from every link of a chain the locals type one by one
/// holds the polish's heap to the size of the text: who reads a local is
/// kept once, not once per reading.
#[test]
fn a_local_copied_from_each_link_of_a_chain_holds_little_heap() {
    let _serial = serial();
    let [short, long] = [1500, 3000].map(|links| {
        let text = a_chain_with_a_local_copied_from_each_link(links);
        super::measured(|| polished_quickly(&text)).1
    });
    assert!(
        long < 3 * short,
        "{short} bytes at 1500 links, {long} at 3000"
    );
}
