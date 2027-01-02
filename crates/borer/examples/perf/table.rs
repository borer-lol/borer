//! Every scenario, by area.

use std::path::PathBuf;

use borer::index::{self, CodeIndex, FNV_SEED, Matcher, fnv1a};
use borer_engine::analysis::classes::{ClassLayout, class_layout};
use borer_engine::analysis::decompile::{Detail, answer, decompile_shown_all};
use borer_engine::analysis::find::{Query, everywhere};
use borer_engine::analysis::libnames::find_library_names;
use borer_engine::analysis::render::{
    FunctionOrder, GRAPH_DEPTH_MAX, GRAPH_NODES_MAX, Level, Walk, call_children, call_graph,
    function_rows, symbol_rows,
};
use borer_engine::analysis::stats::string_density;
use borer_engine::analysis::{Analysis, Analyzed, Overlay, resolve};
use borer_engine::program::{Arch, Program};
use borer_engine::search::{find_bytes, find_masked, find_text, form, parse_masked};
use borer_engine::strings::walk::{StringEncoding, WALK_MIN, string_rows};
use borer_engine::table::Window;

use crate::measure::{Scenario, Sizes, scenario, shown};
use crate::programs::{self, Ready, family_entry, ready};
use crate::real;
use crate::rtti::{Spread, rtti_classes};
use crate::shapes::{ENTRY, calls_in_a_row, image, jumps_back, tail_chain};

/// Rows a search or a grep is asked for.
const PAGE: usize = 200;
/// Functions of a real binary [`real_binaries`] decompiles, evenly spread.
const SAMPLE: usize = 64;

/// Returns every scenario, area by area.
pub(crate) fn all() -> Vec<Scenario> {
    [
        loads(),
        analyses(),
        cold_decompiles(),
        repeated_decompiles(),
        sweeps(),
        indexes(),
        searches(),
        function_pages(),
        string_pages(),
        symbol_lookups(),
        class_queries(),
        graphs(),
        real_binaries(),
    ]
    .into_iter()
    .flatten()
    .collect()
}

/// Loads a file from its bytes.
///
/// # Arguments
///
/// * `bytes` - The file, taken.
fn loaded(bytes: &mut Vec<u8>) -> Program {
    Program::from_bytes(PathBuf::from("perf"), std::mem::take(bytes)).expect("it loads")
}

/// A public field of a result, by name.
type Field<'a> = (&'static str, &'a dyn std::fmt::Debug);

/// Returns every public field of a program but its bytes, which
/// [`program_hash`] hashes as they are.
///
/// # Arguments
///
/// * `p` - The program.
fn program_fields(p: &Program) -> [Field<'_>; 23] {
    [
        ("path", &p.path),
        ("format", &p.format),
        ("arch", &p.arch),
        ("is_64", &p.is_64),
        ("entry", &p.entry),
        ("image_base", &p.image_base),
        ("sections", &p.sections),
        ("symbols", &p.symbols),
        ("function_ranges", &p.function_ranges),
        ("headers", &p.headers),
        ("debug_functions", &p.debug_functions),
        ("debug_types", &p.debug_types),
        ("debug_typedefs", &p.debug_typedefs),
        ("debug_globals", &p.debug_globals),
        ("pdb", &p.pdb),
        ("pdb_record", &p.pdb_record),
        ("pdb_source", &p.pdb_source),
        ("flat_fallback", &p.flat_fallback),
        ("relocs", &p.relocs),
        ("go", &p.go),
        ("clr", &p.clr),
        ("parent", &p.parent),
        ("modes", &p.modes),
    ]
}

/// Hashes what loading a file found.
///
/// # Arguments
///
/// * `p` - The program.
fn program_hash(p: &Program) -> u64 {
    shown(&(program_fields(p), fnv1a(FNV_SEED, &p.bytes)))
}

/// Returns every public field of an analysis but the memo store, whose
/// contents say what was asked and not what was found.
///
/// # Arguments
///
/// * `a` - The analysis.
fn analysis_fields(a: &Analysis) -> [Field<'_>; 25] {
    [
        ("functions", &a.functions),
        ("xrefs", &a.xrefs),
        ("jump_tables", &a.jump_tables),
        ("indexed_tables", &a.indexed_tables),
        ("throw_sites", &a.throw_sites),
        ("unread_tables", &a.unread_tables),
        ("cut_walks", &a.cut_walks),
        ("param_values", &a.param_values),
        ("wide_args", &a.wide_args),
        ("packs", &a.packs),
        ("pack_names", &a.pack_names),
        ("pack_imports", &a.pack_imports),
        ("library_names", &a.library_names),
        ("pack_scripts", &a.pack_scripts),
        ("further_parents", &a.further_parents),
        ("incomplete", &a.incomplete),
        ("noreturn", &a.noreturn),
        ("qt", &a.qt),
        ("objc", &a.objc),
        ("crypto", &a.crypto),
        ("recognized", &a.recognized),
        ("refs_by_function", &a.refs_by_function),
        ("clones", &a.clones),
        ("shapes", &a.shapes),
        ("classes", &a.classes),
    ]
}

/// Hashes what discovery found.
///
/// # Arguments
///
/// * `a` - The analysis.
fn analysis_hash(a: &Analysis) -> u64 {
    shown(&analysis_fields(a))
}

/// Returns the answer `decompile` gives for one function.
///
/// # Arguments
///
/// * `r` - The analyzed program.
/// * `entry` - The function.
fn answered(r: &Ready, entry: u64) -> String {
    answer(&r.p, &r.a, &r.o, entry, Detail::Full).expect("it decompiles")
}

/// Returns the answer `decompile` gives for every function, one by one.
///
/// # Arguments
///
/// * `r` - The analyzed program.
fn answered_all(r: &Ready) -> Vec<String> {
    r.entries.iter().map(|&e| answered(r, e)).collect()
}

/// The `load` area: a file's bytes to a program.
fn loads() -> Vec<Scenario> {
    let of = |name, what, setup| {
        let sizes = Sizes::Of("functions", &[2_000, 8_000, 32_000]);
        scenario(name, what, sizes, setup, loaded, program_hash)
    };
    vec![
        of(
            "load/pe",
            "a PE that exports every function",
            programs::pe_file,
        ),
        of("load/elf", "an ELF with a symbol table", programs::elf_file),
        of(
            "load/macho",
            "a Mach-O with a symbol table",
            programs::macho_file,
        ),
        of(
            "load/dwarf",
            "an ELF with a DWARF unit per function",
            programs::dwarf_file,
        ),
    ]
}

/// The `analysis` area: a program to its functions and references, on
/// programs that each make one step the largest.
fn analyses() -> Vec<Scenario> {
    let of = |name, what, sizes, setup| {
        scenario(
            name,
            what,
            sizes,
            setup,
            |p: &mut Program| Analysis::compute(p),
            analysis_hash,
        )
    };
    vec![
        of(
            "analysis/discovery",
            "small functions that call each other",
            Sizes::Of("functions", &[1_000, 4_000, 16_000]),
            programs::family,
        ),
        of(
            "analysis/references",
            "functions that read one shared table",
            Sizes::Of("functions", &[1_000, 4_000, 16_000]),
            programs::readers,
        ),
        of(
            "analysis/noreturn",
            "a chain of calls that never return",
            Sizes::Of("functions", &[500, 2_000, 8_000]),
            programs::noreturn_chain,
        ),
        of(
            "analysis/returns",
            "a chain of tail calls whose last result is read",
            Sizes::Of("functions", &[1_000, 4_000, 16_000]),
            |n| tail_chain(n).0,
        ),
        of(
            "analysis/classes",
            "vtables whose classes share their bases",
            Sizes::Of("classes", &[500, 1_000, 2_000]),
            |n| rtti_classes(n, 16, Spread::OneBase),
        ),
        scenario(
            "analysis/library-names",
            "the shipped signatures against a PE they match nowhere",
            Sizes::Of("functions", &[1_000, 4_000, 16_000]),
            |n| ready(loaded(&mut programs::pe_file(n))),
            |r| find_library_names(&r.p, &r.a),
            shown,
        ),
    ]
}

/// The `decompile` area's first part: one function, nothing memoized.
fn cold_decompiles() -> Vec<Scenario> {
    /// Analyzes a function's image.
    fn one((code, arch): (Vec<u8>, Arch)) -> Ready {
        ready(image(code, arch))
    }
    let of = |name, what, unit, sizes, setup| {
        let sizes = Sizes::Of(unit, sizes);
        scenario(
            name,
            what,
            sizes,
            setup,
            |r: &mut Ready| answered(r, ENTRY),
            shown,
        )
    };
    vec![
        of(
            "decompile/straight",
            "one block of loads and stores",
            "steps",
            &[100, 400, 1_600],
            |n| one(programs::straight(n)),
        ),
        of(
            "decompile/blocks",
            "ifs in a row",
            "ifs",
            &[50, 200, 800],
            |n| one(programs::blocks(n)),
        ),
        of(
            "decompile/nesting",
            "ifs inside each other",
            "levels",
            &[10, 20, 40],
            |n| one(programs::nested(n)),
        ),
        of(
            "decompile/switch",
            "a switch through a jump table",
            "cases",
            &[32, 128, 512],
            |n| ready(programs::switch(n)),
        ),
        of(
            "decompile/locals",
            "frame slots a computed load may read",
            "slots",
            &[50, 200, 800],
            |n| one(programs::locals(n)),
        ),
        of(
            "decompile/calls",
            "calls in a row",
            "calls",
            &[50, 200, 800],
            |n| one(calls_in_a_row(n, &[], |_| vec![0xc3])), // ASM: ret
        ),
        of(
            "decompile/floats",
            "doubles multiplied in memory",
            "doubles",
            &[50, 200, 800],
            |n| one(programs::floats(n)),
        ),
        of(
            "decompile/x86-32",
            "a 32-bit chain of jumps back",
            "jumps",
            &[50, 200, 800],
            |n| one(jumps_back(n)),
        ),
        of(
            "decompile/arm64",
            "one arm64 block of loads and stores",
            "steps",
            &[100, 400, 1_600],
            |n| one(programs::arm64(n)),
        ),
    ]
}

/// The `decompile` area's other part: many functions, and answers asked for
/// again.
fn repeated_decompiles() -> Vec<Scenario> {
    vec![
        scenario(
            "decompile/tiny",
            "functions of two instructions, one by one",
            Sizes::Of("functions", &[250, 1_000, 4_000]),
            |n| ready(programs::tiny(n)),
            |r| answered_all(r),
            shown,
        ),
        scenario(
            "decompile/warm",
            "one answer asked for again",
            Sizes::Of("calls", &[250, 1_000, 4_000]),
            |n| {
                let r = ready(image(programs::blocks(50).0, Arch::X86_64));
                answered(&r, ENTRY);
                (r, n)
            },
            |(r, n)| (1..*n).fold(answered(r, ENTRY), |_, _| answered(r, ENTRY)),
            shown,
        ),
        scenario(
            "decompile/renamed",
            "every answer again after one function was renamed",
            Sizes::Of("functions", &[250, 1_000, 4_000]),
            |n| {
                let r = ready(programs::family(n));
                answered_all(&r);
                r
            },
            |r| {
                let mut names = r.o.names.clone();
                names.insert(family_entry(1), "renamed".to_owned());
                let after = Overlay {
                    names,
                    ..r.o.clone()
                };
                r.a.derived.moved(&r.a, &r.o, &after);
                r.o = after;
                answered_all(r)
            },
            shown,
        ),
    ]
}

/// The `sweep` area: every function of a program, on every core.
fn sweeps() -> Vec<Scenario> {
    let of = |name, what, sizes, setup| {
        scenario(
            name,
            what,
            sizes,
            setup,
            |r: &mut Ready| decompile_shown_all(&r.p, &r.a, &r.o, &r.entries),
            shown,
        )
    };
    vec![
        of(
            "sweep/small",
            "many small functions",
            Sizes::Of("functions", &[500, 2_000, 8_000]),
            |n| ready(programs::family(n)),
        ),
        of(
            "sweep/huge",
            "200 small functions and one large one",
            Sizes::Of("steps", &[400, 1_600]),
            |n| ready(programs::one_huge(n)),
        ),
        of(
            "sweep/named",
            "small functions a project names, every one",
            Sizes::Of("functions", &[500, 2_000, 8_000]),
            programs::one_class,
        ),
    ]
}

/// Builds an index whose records share a body and need a line scan.
///
/// # Arguments
///
/// * `n` - The number of functions.
/// * `text` - The body of each function.
fn grep_index(n: usize, text: &str) -> CodeIndex {
    CodeIndex {
        key: index::IndexKey {
            program: 0,
            engine: 0,
        },
        functions: (0..n)
            .map(|i| index::IndexedFunction {
                entry: borer_engine::num::from_usize(i),
                name: format!("function_{i}"),
                text: text.to_owned(),
            })
            .collect(),
        postings: index::Postings::default(),
    }
}

/// The `index` area: the code index, and greps over it.
fn indexes() -> Vec<Scenario> {
    /// Builds the index of a program.
    fn built(r: &Ready) -> CodeIndex {
        index::build(&r.p, &r.a, &r.o)
    }
    /// Hashes an index without the key, which names the build.
    fn index_hash(i: &CodeIndex) -> u64 {
        let CodeIndex {
            key: _,
            functions,
            postings,
        } = i;
        shown(&(functions, postings))
    }
    let sizes = || Sizes::Of("functions", &[500, 2_000, 8_000]);
    let of = |name, what, setup| {
        scenario(
            name,
            what,
            sizes(),
            setup,
            |(i, m): &mut (CodeIndex, Matcher)| index::grep(i, m, ""),
            shown,
        )
    };
    vec![
        scenario(
            "index/build",
            "every function's text and its trigrams",
            sizes(),
            |n| ready(programs::family(n)),
            |r| built(r),
            index_hash,
        ),
        scenario(
            "index/encode",
            "an index written to memory",
            sizes(),
            |n| {
                let mut i = built(&ready(programs::family(n)));
                i.key.engine = 0;
                i
            },
            |i| {
                let mut out = Vec::new();
                index::encode(i, &mut out).expect("memory takes every write");
                out
            },
            |out| fnv1a(FNV_SEED, out),
        ),
        scenario(
            "index/grep-page",
            "a short page from a match on every long line",
            sizes(),
            |n| grep_index(n, &format!("value = {};\n", "x".repeat(240)).repeat(4)),
            |i| {
                index::grep_tsv(
                    i,
                    &Analysis::default(),
                    &Overlay::default(),
                    "=",
                    "",
                    Window::first(PAGE),
                )
                .expect("a literal parses")
            },
            shown,
        ),
        of(
            "index/grep-declaration",
            "one matching declaration followed by 128 nonmatching statements",
            |n| {
                let text = format!("uint32_t item;\n\n{}", "value += 1;\n".repeat(128));
                (grep_index(n, &text), Matcher::Literal("item".to_owned()))
            },
        ),
        of("index/grep-text", "a literal one function holds", |n| {
            let i = built(&ready(programs::family(n)));
            (i, Matcher::parse("f000123").expect("it parses"))
        }),
        of(
            "index/grep-regex",
            "a regular expression over every line",
            |n| {
                let i = built(&ready(programs::family(n)));
                (i, Matcher::parse("re:return .*7;").expect("it parses"))
            },
        ),
    ]
}

/// The `search` area: bytes, text, values and names.
fn searches() -> Vec<Scenario> {
    vec![
        scenario(
            "search/annotation-page",
            "one page of findings with questions counted separately",
            Sizes::Of("comments", &[10_000, 40_000, 160_000]),
            programs::comments,
            |o| {
                borer_engine::analysis::render::annotations_tsv(
                    o,
                    &borer_engine::text::Filter::new(None),
                    0,
                    PAGE,
                    false,
                )
            },
            shown,
        ),
        scenario(
            "search/bytes",
            "a byte pattern with a wildcard",
            Sizes::Of("KiB", &[1_024, 4_096, 16_384]),
            programs::noise,
            |p| find_bytes(p, &[Some(0x48), Some(0x8b), None, Some(0x24)], 0).expect("it answers"),
            shown,
        ),
        scenario(
            "search/masked",
            "a pattern with a half-known byte",
            Sizes::Of("KiB", &[1_024, 4_096, 16_384]),
            programs::noise,
            |p| {
                let pattern = parse_masked("48 8b 4? 24").expect("a pattern");
                find_masked(p, &pattern, 0).expect("it answers")
            },
            shown,
        ),
        scenario(
            "search/text",
            "a text among messages",
            Sizes::Of("messages", &[10_000, 40_000, 160_000]),
            programs::messages,
            |p| find_text(p, "code 1234", 0).expect("it answers"),
            shown,
        ),
        scenario(
            "search/value",
            "an immediate among instructions",
            Sizes::Of("functions", &[1_000, 4_000, 16_000]),
            |n| ready(programs::family(n)),
            |r| {
                let page = Window::first(PAGE);
                form::search_tsv(&r.p, &r.a, &r.o, "value:0x123,width=4", page).expect("it answers")
            },
            shown,
        ),
        scenario(
            "search/names",
            "part of a name in every table",
            Sizes::Of("functions", &[1_000, 4_000, 16_000]),
            |n| ready(programs::family(n)),
            |r| everywhere(&r.p, &r.a, &r.o, &Query::parse("f0001"), PAGE),
            shown,
        ),
    ]
}

/// Measures how a page or a count scales with the number of functions.
fn function_pages() -> Vec<Scenario> {
    let sizes = || Sizes::Of("functions", &[1_000, 4_000, 16_000]);
    let setup = |n| ready(programs::family(n));
    vec![
        scenario(
            "search/function-count",
            "the function count with largest-first ordering requested",
            sizes(),
            setup,
            |r| function_rows(&r.a, &r.o, None, FunctionOrder::Size, 0, 0),
            shown,
        ),
        scenario(
            "search/function-largest",
            "one page of the largest functions",
            sizes(),
            setup,
            |r| function_rows(&r.a, &r.o, None, FunctionOrder::Size, 0, PAGE),
            shown,
        ),
    ]
}

/// Builds the string walks and the default page's literal groups before timing.
///
/// # Arguments
///
/// * `n` - The number of messages in the image.
fn warm_strings(n: usize) -> Ready {
    let r = ready(programs::messages(n));
    drop(string_rows(
        &r.p,
        &r.a,
        StringEncoding::Both,
        WALK_MIN,
        None,
        0,
        1,
    ));
    r
}

/// Separates the cost of the initial string walk from revisiting a held image.
fn string_pages() -> Vec<Scenario> {
    let sizes = || Sizes::Of("messages", &[10_000, 40_000, 160_000]);
    let first =
        |r: &mut Ready| string_rows(&r.p, &r.a, StringEncoding::Both, WALK_MIN, None, 0, PAGE);
    vec![
        scenario(
            "search/string-cold",
            "the first string page, including both walks and literal grouping",
            sizes(),
            |n| ready(programs::messages(n)),
            first,
            shown,
        ),
        scenario(
            "search/string-page",
            "one page from the cached string walks",
            sizes(),
            warm_strings,
            first,
            shown,
        ),
        scenario(
            "search/string-density",
            "bytes covered by cached strings in each 4 KiB window",
            sizes(),
            warm_strings,
            |r| string_density(&r.p, &r.a, 4096),
            shown,
        ),
        scenario(
            "search/string-count",
            "the total from the cached string walks with no rows requested",
            sizes(),
            warm_strings,
            |r| string_rows(&r.p, &r.a, StringEncoding::Both, WALK_MIN, None, 0, 0),
            shown,
        ),
    ]
}

/// Symbol pages and lookups over mangled names.
fn symbol_lookups() -> Vec<Scenario> {
    let sizes = || Sizes::Of("symbols", &[10_000, 40_000, 160_000]);
    vec![
        scenario(
            "search/symbol-page",
            "one unfiltered page from the middle of the symbol table",
            sizes(),
            |n| ready(programs::mangled(n)),
            |r| {
                let offset = r.p.symbols.len() / 2;
                symbol_rows(&r.p, &Analyzed::Held(&r.a), None, None, offset, PAGE)
            },
            shown,
        ),
        scenario(
            "search/symbols",
            "one page of the symbols whose demangled name holds a text",
            sizes(),
            |n| ready(programs::mangled(n)),
            |r| {
                let filter = Some("::get(");
                symbol_rows(&r.p, &Analyzed::Held(&r.a), None, filter, 0, PAGE)
            },
            shown,
        ),
        scenario(
            "search/first-name",
            "the first address asked for by name",
            sizes(),
            |n| ready(programs::mangled(n)),
            |r| resolve(&r.p, &r.a, &r.o, "_ZN3app7c0000013getERKNS_6StringEi"),
            shown,
        ),
        scenario(
            "search/first-find",
            "the first find over every table",
            sizes(),
            |n| ready(programs::mangled(n)),
            |r| everywhere(&r.p, &r.a, &r.o, &Query::parse("c000001"), PAGE),
            shown,
        ),
    ]
}

/// The `class` area: what a class's methods show of it.
fn class_queries() -> Vec<Scenario> {
    /// Reads the layout of the one class of [`programs::one_class`].
    fn layout(r: &mut Ready) -> ClassLayout {
        class_layout(&r.p, &r.a, &r.o, "app::Big").expect("it has methods")
    }
    let sizes = || Sizes::Of("methods", &[50, 100, 200, 400]);
    vec![
        scenario(
            "class/layout",
            "a layout, no method decompiled before",
            sizes(),
            programs::one_class,
            layout,
            shown,
        ),
        scenario(
            "class/again",
            "a layout asked for again",
            sizes(),
            |n| {
                let mut r = programs::one_class(n);
                layout(&mut r);
                r
            },
            layout,
            shown,
        ),
    ]
}

/// The `graph` area: who calls whom.
fn graphs() -> Vec<Scenario> {
    vec![
        scenario(
            "graph/call-tree",
            "one level of the call tree for every function",
            Sizes::Of("functions", &[250, 1_000, 4_000]),
            |n| ready(programs::family(n)),
            |r| {
                let level = |&e: &u64| call_children(&r.p, &r.a, &r.o, e, Level::Callees);
                r.entries.iter().map(level).collect::<Vec<_>>()
            },
            shown,
        ),
        scenario(
            "graph/callees",
            "the deepest and widest call graph from the root",
            Sizes::Of("functions", &[250, 1_000, 4_000]),
            |n| ready(programs::family(n)),
            |r| {
                let (depth, cap) = (GRAPH_DEPTH_MAX, GRAPH_NODES_MAX);
                call_graph(&r.p, &r.a, &r.o, ENTRY, Walk::Callees, depth, cap)
            },
            shown,
        ),
    ]
}

/// The `real` area: the binaries [`real::BINARIES`] names.
fn real_binaries() -> Vec<Scenario> {
    /// Loads the binary at a place in the list.
    fn at(k: usize) -> Program {
        real::load(&real::files()[k])
    }
    vec![
        scenario(
            "real/load",
            "a file and its PDB from disk",
            Sizes::Files,
            |k| real::files().swap_remove(k),
            |path| real::load(path),
            program_hash,
        ),
        scenario(
            "real/analysis",
            "its functions and references",
            Sizes::Files,
            at,
            |p: &mut Program| Analysis::compute(p),
            analysis_hash,
        ),
        scenario(
            "real/decompile",
            "a sample of its functions, one by one",
            Sizes::Files,
            |k| {
                let mut r = ready(at(k));
                let step = (r.entries.len() / SAMPLE).max(1);
                r.entries = r.entries.into_iter().step_by(step).take(SAMPLE).collect();
                r
            },
            |r| {
                let text = |&e: &u64| answer(&r.p, &r.a, &r.o, e, Detail::Full);
                r.entries.iter().map(text).collect::<Vec<_>>()
            },
            shown,
        ),
    ]
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    /// Every area this table promises.
    const AREAS: [&str; 9] = [
        "analysis",
        "class",
        "decompile",
        "graph",
        "index",
        "load",
        "real",
        "search",
        "sweep",
    ];

    /// A name finds one scenario, and every area has one.
    #[test]
    fn names_are_unique_and_cover_every_area() {
        let all = all();
        let names: BTreeSet<&str> = all.iter().map(|s| s.name).collect();
        assert_eq!(names.len(), all.len());
        let areas: BTreeSet<&str> = names
            .iter()
            .map(|n| n.split_once('/').expect("area/case").0)
            .collect();
        assert_eq!(areas, BTreeSet::from(AREAS));
    }

    /// Returns the fields a struct's pretty debug form shows.
    fn shown_fields(value: &dyn std::fmt::Debug) -> BTreeSet<String> {
        format!("{value:#?}")
            .lines()
            .filter_map(|line| line.strip_prefix("    "))
            .filter(|line| !line.starts_with(' '))
            .filter_map(|line| line.split_once(':'))
            .map(|(field, _)| field.to_owned())
            .collect()
    }

    /// A field added to a program or an analysis is hashed, or named here with
    /// the reason it is not an answer.
    #[test]
    fn hashes_cover_every_field() {
        /// Hashed as they are, and an index of `sections` and a hash of
        /// `bytes`, both private.
        const PROGRAM: [&str; 3] = ["bytes", "section_index", "digest"];
        /// The memo store, and private indexes of the public fields.
        const ANALYSIS: [&str; 5] = [
            "derived",
            "entry_index",
            "block_index",
            "symbol_index",
            "import_index",
        ];
        let r = ready(programs::family(2));
        let named = |fields: &[Field<'_>], others: &[&str]| -> BTreeSet<String> {
            let fields = fields.iter().map(|(field, _)| *field);
            let others = others.iter().copied();
            fields.chain(others).map(str::to_owned).collect()
        };
        assert_eq!(shown_fields(&r.p), named(&program_fields(&r.p), &PROGRAM));
        assert_eq!(shown_fields(&r.a), named(&analysis_fields(&r.a), &ANALYSIS));
    }

    /// Growth is read off the sizes, so there are at least two, ascending.
    #[test]
    fn sizes_ascend() {
        for s in all() {
            if let Sizes::Of(_, sizes) = s.sizes {
                assert!(sizes.len() >= 2, "{}", s.name);
                assert!(sizes.is_sorted_by(|a, b| a < b), "{}", s.name);
            }
        }
    }

    /// Every synthetic scenario runs at its smallest size, and answers the
    /// same twice.
    #[test]
    fn every_scenario_answers_the_same_twice() {
        for s in all() {
            if let Sizes::Of(_, [least, ..]) = s.sizes {
                assert_eq!(s.answer(*least), s.answer(*least), "{}", s.name);
            }
        }
    }

    /// The built files and shapes are what they claim: every function is
    /// found, and each shape decompiles to its own construct.
    #[test]
    fn programs_have_the_shape_they_claim() {
        let mut files = [
            ("pe", programs::pe_file(50)),
            ("elf", programs::elf_file(50)),
            ("mach-o", programs::macho_file(50)),
            ("dwarf", programs::dwarf_file(50)),
        ];
        for (what, bytes) in &mut files {
            let r = ready(loaded(bytes));
            assert_eq!(r.entries.len(), 50, "{what}");
        }
        let dwarf = loaded(&mut programs::dwarf_file(50));
        assert_eq!(dwarf.debug_functions.len(), 50);
        let chain = ready(programs::noreturn_chain(50));
        assert_eq!(chain.a.noreturn.len(), 50);
        let text = answered(&ready(programs::switch(32)), ENTRY);
        assert!(text.contains("switch"), "{text}");
        let text = answered(&ready(image(programs::nested(10).0, Arch::X86_64)), ENTRY);
        assert_eq!(text.matches("if (").count(), 10, "{text}");
    }
}
