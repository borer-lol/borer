//! What a decompile view answers of its lines.
//!
//! The token under a byte, the uses of a referent, the instructions its
//! checked header line names, and the variable a name is, which the edit
//! path renames it by.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::view::{TEXT, exported_four, filling, tokens};
use borer_engine::analysis::apply::from_pointer;
use borer_engine::analysis::decompile::decompile_named;
use borer_engine::analysis::decompile::replay::{BlockCheck, Claim, Disagreement, TextCheck};
use borer_engine::analysis::decompile::view::{view, view_of};
use borer_engine::analysis::edit::{self, Edit, Force, Line, commit, offer, plan};
use borer_engine::analysis::protos::{Proto, VarKey, slot_words};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::dwarf::{Extent, Subprogram};
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
use borer_engine::view::{Kind, Ref, USES_MAX};
use std::collections::BTreeMap;

/// Every byte of a decompile view's lines lies in the token `token_at` gives.
///
/// That is the one [`tokens`](borer_engine::view::View::tokens) spans it
/// with; past a line's end there is none, and no line answers an
/// instruction address.
#[test]
fn token_at_finds_the_token_holding_each_byte() {
    let p = filling(false);
    let a = Analysis::compute(&p);
    let v = view(&p, &a, &Overlay::default(), TEXT).expect("a view");
    let mut many = 0;
    for i in 0..v.lines() {
        let len = v.line(i).expect("a line").len();
        let toks: Vec<_> = v.tokens(i).collect();
        many += usize::from(toks.len() > 1);
        for byte in 0..len {
            let want = toks.iter().find(|(span, ..)| span.contains(&byte)).cloned();
            assert_eq!(v.token_at(i, byte), want, "line {i} byte {byte}");
        }
        assert_eq!(v.token_at(i, len), None, "line {i}");
        assert_eq!(v.address(i), None, "line {i}");
    }
    assert!(many > 3, "{}", v.spell());
    assert_eq!(v.token_at(v.lines(), 0), None);
}

/// The uses of a local are each line and range its name is spelled on in
/// code, in order, and no other; a referent no token links to has none.
#[test]
fn uses_of_a_local_are_where_it_is_spelled() {
    let p = filling(false);
    let a = Analysis::compute(&p);
    let v = view(&p, &a, &Overlay::default(), TEXT).expect("a view");
    let text = v.spell();
    let local = tokens(&v)
        .into_iter()
        .find_map(|(_, w, kind, _)| {
            (kind == Kind::Variable && w.starts_with("local_")).then_some(w)
        })
        .expect("a local");
    let local = local.as_str();
    let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    let want: Vec<(usize, std::ops::Range<usize>)> = text
        .split('\n')
        .enumerate()
        .filter(|(_, l)| !l.starts_with("//"))
        .flat_map(|(i, l)| {
            l.match_indices(local)
                .filter(move |&(at, _)| {
                    !word(l[..at].chars().next_back())
                        && !word(l[at + local.len()..].chars().next())
                })
                .map(move |(at, _)| (i, at..at + local.len()))
        })
        .collect();
    assert!(want.len() > 1, "{text}");
    let (stack, _, frame) = slot_words(&p, TEXT);
    let r = Ref::Variable {
        function: TEXT,
        name: local.into(),
        key: VarKey::parse(local, stack, frame).ok(),
    };
    let total = want.len();
    assert_eq!(v.uses(&r), (want, total), "{text}");
    assert_eq!(v.uses(&Ref::Function(TEXT + 1)), (Vec::new(), 0));
}

/// A referent used past the cap shows the first [`USES_MAX`] uses in line
/// order and counts every one.
#[test]
fn uses_past_the_cap_are_counted_in_all() {
    let p = filling(false);
    let a = Analysis::compute(&p);
    let n = USES_MAX + 1;
    let text = format!(
        "// signature: uint64_t sub_140001000(uint64_t a1)\n{{\n{}}}\n",
        "    a1 = a1;\n".repeat(n)
    );
    let v = view_of(&p, &a, &Overlay::default(), TEXT, &text).expect("a view");
    let r = Ref::Variable {
        function: TEXT,
        name: "a1".into(),
        key: Some(VarKey::Param(0)),
    };
    let linked: Vec<(usize, std::ops::Range<usize>)> = (0..v.lines())
        .flat_map(|i| {
            v.tokens(i)
                .filter(|(.., link)| *link == Some(&r))
                .map(move |(span, ..)| (i, span))
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(linked.len() >= 2 * n, "{}", &text[..200]);
    let (shown, total) = v.uses(&r);
    assert_eq!(total, linked.len());
    assert_eq!(shown, linked[..USES_MAX]);
}

/// The checked line of a header links the function's instructions it names.
///
/// Mid-block ones link too; an address inside an instruction or of another
/// function's code stays comment, as does every address of the other
/// header lines, and the view spells its text.
///
/// The image is [`exported_four`]'s: `fa` runs `sub` at `TEXT`, `call` at
/// `+4`, `add` at `+9` and `ret` at `+0xd`; `fb` starts at `+0x40`.
#[test]
fn a_checked_header_links_only_the_functions_own_instructions() {
    let p = exported_four();
    let a = Analysis::compute(&p);
    let text = "// fa @ 0x140001000: 4 instructions\n\
        // checked vs binary: statements as emitted, 1/1 blocks: 0 proved vs lift; disagree at 0x140001004, 0x140001009, 0x140001002, 0x140001040, 0x14000100d (+1 more); unchecked: C spelling\n\
        // next: borer://solve/0x140001004,a1 (compares against 0x140001009: solve tries it as a1)\n\
        uint64_t fa(void)\n\
        {\n    return fb();\n}\n";
    let v = view_of(&p, &a, &Overlay::default(), TEXT, text).expect("a view");
    assert_eq!(v.spell(), text);
    let line = |i: usize| -> Vec<(String, Kind, Option<Ref>)> {
        let l = v.line(i).expect("a line");
        v.tokens(i)
            .map(|(span, kind, link)| (l[span].to_owned(), kind, link.cloned()))
            .collect()
    };
    let linked: Vec<_> = line(1)
        .into_iter()
        .filter(|(_, kind, _)| *kind != Kind::Comment)
        .collect();
    let at = |off: u64| {
        (
            format!("{:#x}", TEXT + off),
            Kind::Address,
            Some(Ref::Address(TEXT + off)),
        )
    };
    assert_eq!(linked, vec![at(4), at(9), at(0xd)], "{text}");
    assert!(
        line(1)
            .iter()
            .all(|(_, kind, link)| *kind == Kind::Address || link.is_none())
    );
    for i in [0, 2] {
        assert_eq!(line(i).len(), 1, "line {i}: {:?}", line(i));
        assert_eq!(line(i)[0].1, Kind::Comment);
    }
    assert_eq!(v.uses(&Ref::Address(TEXT + 9)), (vec![(1, 100..111)], 1));
}

/// A checked line naming one of the function's instructions ten times
/// links only the first eight: the view decodes a block for each number it
/// looks at, so it looks at no more.
#[test]
fn a_checked_header_links_no_more_than_eight_numbers() {
    let p = exported_four();
    let a = Analysis::compute(&p);
    let named = ["0x140001004"; 10].join(", ");
    let text = format!(
        "// checked vs binary: 1/1 blocks: 0 proved vs lift; disagree at {named}; unchecked: C spelling\nuint64_t fa(void)\n{{\n    return 0;\n}}\n"
    );
    let v = view_of(&p, &a, &Overlay::default(), TEXT, &text).expect("a view");
    assert_eq!(v.spell(), text);
    let (shown, total) = v.uses(&Ref::Address(TEXT + 4));
    assert_eq!(total, 8, "{text}");
    assert!(shown.iter().all(|(i, _)| *i == 0));
}

/// The checked line the replay writes, read in a view, links the
/// function's instructions it names and nothing else: the view reads the
/// replay's own wording.
#[test]
fn the_replays_checked_line_links_the_instructions_it_names() {
    let p = exported_four();
    let a = Analysis::compute(&p);
    let found = [2, 4, 9, 0xd, 0x40].map(|off| Disagreement {
        function: TEXT,
        block: TEXT,
        at: TEXT + off,
        claim: Claim::Memory,
        place: "[rdx]".to_owned(),
        text: 0,
        machine: 1,
        bits: 64,
        lane: false,
        expr: "0".to_owned(),
    });
    let block = BlockCheck::new(TEXT, Ok(Some("differed")), (3, 1), found.to_vec());
    let check = TextCheck::new(vec![block]);
    let text = format!(
        "{}\nuint64_t fa(void)\n{{\n    return 0;\n}}\n",
        check.header()
    );
    let v = view_of(&p, &a, &Overlay::default(), TEXT, &text).expect("a view");
    assert_eq!(v.spell(), text);
    let linked: Vec<Option<Ref>> = v
        .tokens(0)
        .filter(|(_, kind, _)| *kind == Kind::Address)
        .map(|(.., link)| link.cloned())
        .collect();
    let want = [4, 9, 0xd].map(|off| Some(Ref::Address(TEXT + off)));
    assert_eq!(linked, want, "{text}");
}

/// Returns [`filling`]'s one stack local: its spelling and its slot's
/// offset from the entry stack pointer.
#[expect(
    clippy::expect_used,
    clippy::panic,
    reason = "the fixture's local is a slot"
)]
fn filling_local() -> (String, i64) {
    let p = filling(false);
    let a = Analysis::compute(&p);
    let v = view(&p, &a, &Overlay::default(), TEXT).expect("a view");
    let local = tokens(&v)
        .into_iter()
        .find_map(|(_, w, kind, _)| {
            (kind == Kind::Variable && w.starts_with("local_")).then_some(w)
        })
        .expect("a local");
    let (stack, _, frame) = slot_words(&p, TEXT);
    match VarKey::parse(&local, stack, frame) {
        Ok(VarKey::Slot(off)) => (local, off),
        other => panic!("{local} is no slot: {other:?}"),
    }
}

/// Returns a hand-built debug record of the function at [`TEXT`].
///
/// # Arguments
///
/// * `parameters` - The parameters it names, in order.
/// * `locals` - The locals it names, by slot offset.
fn recorded(
    parameters: Vec<borer_engine::dwarf::Parameter>,
    locals: BTreeMap<i64, String>,
) -> Subprogram {
    Subprogram {
        low_pc: TEXT,
        name: "filler".to_owned(),
        extent: Extent::Whole,
        parameters,
        return_type: None,
        locals,
    }
}

/// Returns a debug parameter of an untyped pointer.
///
/// # Arguments
///
/// * `name` - Its name.
fn parameter(name: &str) -> borer_engine::dwarf::Parameter {
    borer_engine::dwarf::Parameter {
        name: name.to_owned(),
        type_name: Some("void *".to_owned()),
    }
}

/// Returns [`filling`]'s image with a hand-built debug record of its
/// function, and its analysis.
///
/// # Arguments
///
/// * `parameters` - The parameters the record names, in order.
/// * `locals` - The locals it names, by slot offset.
fn debugged(
    parameters: Vec<borer_engine::dwarf::Parameter>,
    locals: BTreeMap<i64, String>,
) -> (Program, Analysis) {
    let mut p = filling(false);
    p.debug_functions.push(recorded(parameters, locals));
    let a = Analysis::compute(&p);
    (p, a)
}

/// Returns the edit that names `var` of [`filling`]'s function `name`.
///
/// # Arguments
///
/// * `var` - The variable as the text spells it.
/// * `field` - The offset it reads as when it spells an unnamed field.
/// * `name` - Its new name.
fn rename(var: &str, field: Option<u64>, name: &str) -> [Edit; 1] {
    [Edit::Var {
        entry: TEXT,
        var: var.to_owned(),
        field,
        name: Some(name.to_owned()),
        ty: None,
    }]
}

/// Plans and commits `edits` over an empty overlay, and returns the name
/// the overlay it leaves gives `key` of [`filling`]'s function, with that
/// overlay.
///
/// # Arguments
///
/// * `(p, a)` - The program and its analysis.
/// * `edits` - The edits.
/// * `key` - The variable read back.
#[expect(clippy::expect_used, reason = "a refused edit fails the test")]
fn committed(
    (p, a): (&Program, &Analysis),
    edits: &[Edit],
    key: VarKey,
) -> (Option<String>, Overlay) {
    let mut after = Overlay::default();
    let made = plan(p, a, &after, edits, Force::Refuse).expect("planned");
    commit(p, a, &mut after, &made).expect("committed");
    let named = after.vars.get(&TEXT).and_then(|vs| vs.get(&key));
    (named.map(|v| v.name.clone()), after)
}

/// A local only the debug information names renames through the edit path.
///
/// It links with its slot, and renaming it by that name or by its slot's
/// own spelling states it in the overlay, and the decompile spells the new
/// name.
///
/// The image is [`filling`]'s, its local handed to the import named
/// `packet` by a hand-built debug record.
#[test]
fn a_debug_named_local_renames_through_the_edit_path() {
    let o = Overlay::default();
    let (local, off) = filling_local();
    let key = VarKey::Slot(off);
    let (p, a) = debugged(Vec::new(), BTreeMap::from([(off, "packet".to_owned())]));
    let (stack, shadow, frame) = slot_words(&p, TEXT);
    let text = decompile_named(&p, &a, &o, TEXT).expect("a text");
    assert!(text.contains("packet") && !text.contains(&local), "{text}");
    let v = view(&p, &a, &o, TEXT).expect("a view");
    let linked = tokens(&v)
        .into_iter()
        .find(|(_, w, ..)| w == "packet")
        .map(|(.., kind, link)| (kind, link));
    let want = Ref::Variable {
        function: TEXT,
        name: "packet".into(),
        key: Some(key),
    };
    assert_eq!(linked, Some((Kind::Variable, Some(want))), "{text}");
    for var in ["packet".to_owned(), key.spell(stack, shadow, frame)] {
        let (named, after) = committed((&p, &a), &rename(&var, None, "filled"), key);
        assert_eq!(named.as_deref(), Some("filled"), "{var}");
        let renamed = decompile_named(&p, &a, &after, TEXT).expect("a text");
        assert!(
            renamed.contains("filled") && !renamed.contains("packet"),
            "{var}: {renamed}"
        );
    }
}

/// A debug name that spells another slot's own `local_N` is printed with a `_`.
///
/// It names its slot so in the view and by the edit path. The bare spelling is
/// the other slot's, which the text does not name.
#[test]
fn a_debug_name_spelling_another_slot_is_told_apart() {
    let o = Overlay::default();
    let (local, off) = filling_local();
    let plain = filling(false);
    let (stack, shadow, frame) = slot_words(&plain, TEXT);
    let other = VarKey::Slot(off - 8).spell(stack, shadow, frame);
    let printed = format!("{other}_");
    let (p, a) = debugged(Vec::new(), BTreeMap::from([(off, other.clone())]));
    let v = view(&p, &a, &o, TEXT).expect("a view");
    let words: Vec<(String, Option<Ref>)> = tokens(&v)
        .into_iter()
        .map(|(_, w, .., link)| (w.to_string(), link))
        .collect();
    let named = Ref::Variable {
        function: TEXT,
        name: printed.as_str().into(),
        key: Some(VarKey::Slot(off)),
    };
    assert!(words.iter().all(|(w, _)| *w != other), "{words:?}");
    let mut links = words.iter().filter(|(w, _)| *w == printed);
    let first = links.next().map(|(_, link)| link.clone());
    assert_eq!(first, Some(Some(named)), "{words:?}");
    let why = plan(&p, &a, &o, &rename(&other, None, "filled"), Force::Refuse)
        .err()
        .map(|e| format!("{e:#}"))
        .expect("refused");
    assert!(why.contains(&format!("no variable {other}")), "{why}");
    for var in [&printed, &local] {
        let (named, _) = committed((&p, &a), &rename(var, None, "filled"), VarKey::Slot(off));
        assert_eq!(named.as_deref(), Some("filled"), "{var}");
    }
}

/// A parameter without a name is told apart from one called `a1`, in the text
/// and by the edit path: `filler(void *, void *a1)`.
///
/// The image is [`filling`]'s, whose code reads one parameter.
#[test]
fn an_unnamed_parameter_shares_no_name_with_a_stated_one() {
    let (p, a) = debugged(vec![parameter(""), parameter("a1")], BTreeMap::new());
    let text = decompile_named(&p, &a, &Overlay::default(), TEXT).expect("a text");
    assert!(text.contains("(void *a1, void *a1_)\n"), "{text}");
    for (var, at) in [("a1", 0), ("a1_", 1)] {
        let edits = rename(var, None, "renamed");
        let (named, _) = committed((&p, &a), &edits, VarKey::Param(at));
        assert_eq!(named.as_deref(), Some("renamed"), "{var}");
    }
}

/// A parameter called `result` keeps its name where the text calls nothing
/// else so, and takes a `_` beside the address of the function's result, in
/// the text and by the edit path.
///
/// Both functions store `w0`, one through `x1`, the other through `x8`.
#[test]
fn a_variable_called_result_makes_way_for_the_hidden_one() {
    for (store, printed, hidden) in [
        (0xb900_0020, "result", false), // ASM: str w0, [x1]
        (0xb900_0100, "result_", true), // ASM: str w0, [x8]
    ] {
        let words: [u32; 2] = [store, 0xd65f_03c0]; // ASM: ret
        let mut p = Program::raw(
            words.iter().flat_map(|w| w.to_le_bytes()).collect(),
            Arch::Arm64,
            0,
            Some(TEXT),
            vec![Section::mapped(".text", TEXT, 0, 8, false, true)],
        );
        p.debug_functions = vec![recorded(vec![parameter("result")], BTreeMap::new())];
        let a = Analysis::compute(&p);
        let v = view(&p, &a, &Overlay::default(), TEXT).expect("a view");
        let named = |word: &str| {
            let mut links = tokens(&v).into_iter().filter(|(_, w, ..)| w == word);
            links.find_map(|(.., link)| link)
        };
        let want = |name: &str, key| Ref::Variable {
            function: TEXT,
            name: name.into(),
            key,
        };
        let own = Some(VarKey::Param(0));
        assert_eq!(named(printed), Some(want(printed, own)));
        let result = if hidden { None } else { own };
        assert_eq!(named("result"), Some(want("result", result)));
        let bare = rename("result", None, "stored");
        let made = plan(&p, &a, &Overlay::default(), &bare, Force::Refuse);
        assert_eq!(made.is_err(), hidden, "{printed}");
        let (named, _) = committed((&p, &a), &rename(printed, None, "stored"), VarKey::Param(0));
        assert_eq!(named.as_deref(), Some("stored"));
    }
}

/// A parameter without a name is spelled `aN`, and a stated name of that
/// form, a parameter's or a local's, takes a `_` more, so in the edit path.
///
/// The image is [`filling`]'s, whose code reads one parameter; a function
/// whose debug record lists none has its `aN` kept from a local's too.
#[test]
fn every_stated_name_makes_way_for_an_unnamed_parameter() {
    let off = filling_local().1;
    let locals = |name: &str| BTreeMap::from([(off, name.to_owned())]);
    let parameters = ["", "", "a1", "a1_", ""].map(parameter);
    let (p, a) = debugged(parameters.to_vec(), locals("a2"));
    let text = decompile_named(&p, &a, &Overlay::default(), TEXT).expect("a text");
    let list = "(void *a1, void *a2, void *a1_, void *a1__, void *a5)\n";
    assert!(text.contains(list), "{text}");
    for (var, at) in [("a1", 0), ("a2", 1), ("a1_", 2), ("a1__", 3), ("a5", 4)] {
        let edits = rename(var, None, "renamed");
        let (named, _) = committed((&p, &a), &edits, VarKey::Param(at));
        assert_eq!(named.as_deref(), Some("renamed"), "{var}");
    }
    let (p, a) = debugged(Vec::new(), locals("a1"));
    let text = decompile_named(&p, &a, &Overlay::default(), TEXT).expect("a text");
    assert!(text.contains(" a1)\n") && text.contains("a1_"), "{text}");
}

/// A layout applied to a function, and the prototype offered of it, state a
/// parameter by the name it was given, so the text prints it as before.
///
/// `f(void *, void *x1, void *a2)` stores `edx` at `[rcx+8]`. A prototype
/// cannot state `a2`, so it states the `a2_` printed, and so does a statement
/// of that name alone.
#[test]
fn a_prototype_read_off_a_text_states_the_names_given() {
    let code = vec![0x89, 0x51, 0x08, 0xc3]; // ASM: mov [rcx+8], edx; ret
    let text = Section::mapped(".text", TEXT, 0, 4, false, true);
    let mut p = Program::raw(code, Arch::X86_64, 0, Some(TEXT), vec![text]);
    let parameters = ["", "x1", "a2"].map(parameter).to_vec();
    p.debug_functions = vec![recorded(parameters, BTreeMap::new())];
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    let before = decompile_named(&p, &a, &o, TEXT).expect("a text");
    assert!(before.contains("x1_, void *a2_)\n"), "{before}");
    let names = |proto: &Proto| -> Vec<String> {
        let params = proto.params.iter();
        params.map(|q| q.name.clone()).collect()
    };
    let made = offer(&p, &a, &o, &Ref::Function(TEXT), edit::Kind::Retype).expect("offered");
    let offered = Proto::parse(&made.now).expect("a prototype");
    assert_eq!(names(&offered), ["", "x1", "a2_"], "{}", made.now);
    let (named, _) = committed((&p, &a), &rename("a2_", None, "a2_"), VarKey::Param(2));
    assert_eq!(named.as_deref(), Some("a2_"));
    let made = from_pointer(&p, &a, &o, &format!("{TEXT:#x},rcx"), "Seen").expect("a plan");
    let [(TEXT, proto)] = made.prototypes.as_slice() else {
        panic!("{:?}", made.prototypes);
    };
    assert_eq!(names(proto), ["", "x1", "a2_"], "{}", proto.spell());
    o.prototypes.insert(TEXT, proto.clone());
    let after = decompile_named(&p, &a, &o, TEXT).expect("a text");
    assert!(
        after.contains("(Seen *a1, void *x1_, void *a2__)\n"),
        "{after}"
    );
}

/// A prototype's `x1` renames by that name and by the `x1_` the text prints.
///
/// A type stated under the printed name keeps the given one, and the plan
/// says how a new name prints. Renamed and named back, it has its first name.
///
/// The image is [`filling`]'s, whose code reads one parameter.
#[test]
fn a_prototypes_parameter_named_like_a_register_renames() {
    let p = filling(false);
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    let proto = Proto::parse("void filler(void *x1)").expect("a prototype");
    o.prototypes.insert(TEXT, proto);
    let key = VarKey::Param(0);
    for (var, name, held, shown) in [
        ("x1", "inbound", "inbound", "renders it so"),
        ("x1_", "inbound", "inbound", "renders it so"),
        ("x1_", "x1_", "x1", "renders it as x1_"),
        ("x1", "x2", "x2", "renders it as x2_"),
    ] {
        let made = plan(&p, &a, &o, &rename(var, None, name), Force::Refuse)
            .unwrap_or_else(|e| panic!("{var}: {e:#}"));
        let [Line::Stated { would, .. }] = made.lines() else {
            panic!("{var}: {:?}", made.lines());
        };
        assert!(would.ends_with(shown), "{would}");
        let mut after = o.clone();
        commit(&p, &a, &mut after, &made).expect("committed");
        let named = after.vars.get(&TEXT).and_then(|vs| vs.get(&key));
        assert_eq!(named.map(|v| v.name.as_str()), Some(held), "{var} {name}");
    }
    for (var, name) in [("x1", "inbound"), ("inbound", "x1_")] {
        let made = plan(&p, &a, &o, &rename(var, None, name), Force::Refuse).expect("planned");
        commit(&p, &a, &mut o, &made).expect("committed");
    }
    let named = o.vars.get(&TEXT).and_then(|vs| vs.get(&key));
    assert_eq!(named.map(|v| v.name.as_str()), Some("x1"));
}

/// A parameter named like a global its function stores to links and renames
/// by the `count_` the text prints.
///
/// The bare name is the global's, in the view and in the edit path, and a plan
/// that gives it says how it prints.
#[test]
fn a_parameter_named_like_a_global_renames_by_its_printed_name() {
    let code = vec![0x89, 0x0d, 0xfa, 0x0f, 0x00, 0x00, 0xc3]; // ASM: mov [rip+0xffa], ecx; ret
    let mut p = beside_global(code, Arch::X86_64, "count");
    let o = Overlay::default();
    let a = Analysis::compute(&p);
    let made = plan(&p, &a, &o, &rename("a1", None, "count"), Force::Refuse).expect("planned");
    let [Line::Stated { would, .. }] = made.lines() else {
        panic!("{:?}", made.lines());
    };
    assert!(would.ends_with("renders it as count_"), "{would}");
    p.debug_functions = vec![recorded(vec![parameter("count")], BTreeMap::new())];
    let a = Analysis::compute(&p);
    let v = view(&p, &a, &o, TEXT).expect("a view");
    let keys = |word: &str| -> Vec<Option<VarKey>> {
        let named = tokens(&v).into_iter().filter(|(_, w, ..)| w == word);
        named
            .map(|(.., link)| match link {
                Some(Ref::Variable { key, .. }) => key,
                _ => None,
            })
            .collect()
    };
    let (own, global) = (keys("count_"), keys("count"));
    let first = Some(VarKey::Param(0));
    assert!(
        !own.is_empty() && own.iter().all(|k| *k == first),
        "{own:?}"
    );
    assert!(
        !global.is_empty() && global.iter().all(Option::is_none),
        "{global:?}"
    );
    let bare = plan(&p, &a, &o, &rename("count", None, "stored"), Force::Refuse);
    assert!(bare.is_err(), "{bare:?}");
    let (named, _) = committed(
        (&p, &a),
        &rename("count_", None, "stored"),
        VarKey::Param(0),
    );
    assert_eq!(named.as_deref(), Some("stored"));
}

/// Returns an image of one function at [`TEXT`] and a global a page after it,
/// which a symbol names.
///
/// # Arguments
///
/// * `code` - The function's code.
/// * `arch` - What it runs on.
/// * `name` - The global's name.
fn beside_global(mut code: Vec<u8>, arch: Arch, name: &str) -> Program {
    code.resize(0x2000, 0);
    let sections = vec![
        Section::mapped(".text", TEXT, 0, 0x1000, false, true),
        Section::mapped(".data", TEXT + 0x1000, 0x1000, 0x1000, true, false),
    ];
    let mut p = Program::raw(code, arch, 0, Some(TEXT), sections);
    p.symbols = vec![Symbol {
        name: name.to_owned(),
        addr: TEXT + 0x1000,
        kind: SymbolKind::Data,
    }];
    p
}

/// The signature line a text prints, stated as the function's prototype, is
/// what the text prints of it, however often it is stated.
///
/// One image is [`filling`]'s, its one parameter named `x1` by a hand-built
/// debug record, which then names a local so too. The others are arm64 code
/// that takes the address of its result in `x8`, which is no parameter a
/// prototype states, beside a parameter of its own called `count` or `result`.
#[test]
fn a_printed_signature_stated_again_prints_the_same() {
    let one = debugged(vec![parameter("x1")], BTreeMap::new());
    stated_again(&one, "(void *x1_)");
    let twice = debugged(
        vec![parameter("x1")],
        BTreeMap::from([(-16, "x1".to_owned())]),
    );
    stated_again(&twice, "(void *x1_)");
    let count = through_x8(&STORES_ONE, vec![parameter("count")]);
    stated_again(&count, "(void *result, void *count)");
    let own = through_x8(&STORES_ONE, vec![parameter("result")]);
    stated_again(&own, "(void *result, void *result_)");
}

/// A parameter called `result` beside a global of that name prints with more
/// than one `_`, and stated again the hidden address is still told from it.
#[test]
fn a_parameter_called_result_beside_a_global_stated_again_prints_the_same() {
    let words: [u32; 4] = [
        0xb900_0100, // ASM: str w0, [x8]
        0xb000_0009, // ASM: adrp x9, #0x1000
        0xb900_0120, // ASM: str w0, [x9]
        0xd65f_03c0, // ASM: ret
    ];
    let code = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut p = beside_global(code, Arch::Arm64, "result");
    p.debug_functions = vec![recorded(vec![parameter("result")], BTreeMap::new())];
    let a = Analysis::compute(&p);
    stated_again(&(p, a), "(void *result, void *result___)");
}

/// Two parameters that both make way for a global are stated by their given
/// names, though the first prints as the second is given.
#[test]
fn parameters_that_make_way_together_stated_again_print_the_same() {
    let code = vec![
        0x01, 0xd1, // ASM: add ecx, edx
        0x89, 0x0d, 0xf8, 0x0f, 0x00, 0x00, // ASM: mov [rip+0xff8], ecx
        0xc3, // ASM: ret
    ];
    let mut p = beside_global(code, Arch::X86_64, "count");
    let parameters = vec![parameter("count"), parameter("count_")];
    p.debug_functions = vec![recorded(parameters, BTreeMap::new())];
    let a = Analysis::compute(&p);
    stated_again(&(p, a), "(void *count_, void *count__)");
}

/// Stores one argument through the address of the result.
const STORES_ONE: [u32; 2] = [
    0xb900_0100, // ASM: str w0, [x8]
    0xd65f_03c0, // ASM: ret
];

/// Stores two arguments through the address of the result.
const STORES_TWO: [u32; 3] = [
    0xb900_0100, // ASM: str w0, [x8]
    0xb900_0501, // ASM: str w1, [x8, #4]
    0xd65f_03c0, // ASM: ret
];

/// Returns arm64 code with a hand-built debug record, and its analysis.
///
/// # Arguments
///
/// * `words` - The code, which stores through the address of its result.
/// * `parameters` - The parameters the record names, in order.
fn through_x8(
    words: &[u32],
    parameters: Vec<borer_engine::dwarf::Parameter>,
) -> (Program, Analysis) {
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let len = u64::try_from(code.len()).unwrap_or(0);
    let text = Section::mapped(".text", TEXT, 0, len, false, true);
    let mut p = Program::raw(code, Arch::Arm64, 0, Some(TEXT), vec![text]);
    p.debug_functions = vec![recorded(parameters, BTreeMap::new())];
    let a = Analysis::compute(&p);
    (p, a)
}

/// A parameter of the function's own called `result` stays in the prototype
/// offered, however often that is accepted unchanged.
///
/// The text prints it as `result_` beside the address in `x8`. The offer
/// leaves that address out and calls the parameter by its name. A second one
/// called `result_` is no sign that the first is that address.
#[test]
fn an_offered_prototype_keeps_a_parameter_called_result() {
    let one = (
        &STORES_ONE[..],
        vec!["result"],
        "(void *result, void *result_)\n",
    );
    let two = (
        &STORES_TWO[..],
        vec!["result", "result_"],
        "(void *result, void *result_, void *result__)\n",
    );
    for (words, given, printed) in [one, two] {
        let (p, a) = through_x8(words, given.iter().copied().map(parameter).collect());
        let mut o = Overlay::default();
        for _ in 0..3 {
            let text = decompile_named(&p, &a, &o, TEXT).expect("a text");
            assert!(text.contains(printed), "{text}");
            let made =
                offer(&p, &a, &o, &Ref::Function(TEXT), edit::Kind::Retype).expect("offered");
            let proto = Proto::parse(&made.now).expect("a prototype");
            let names: Vec<&str> = proto.params.iter().map(|q| q.name.as_str()).collect();
            assert_eq!(names, given, "{}", made.now);
            let edits = [Edit::Proto { entry: TEXT, proto }];
            let made = plan(&p, &a, &o, &edits, Force::Refuse).expect("planned");
            commit(&p, &a, &mut o, &made).expect("committed");
        }
    }
}

/// A variable takes no name another one of the function has by its prototype
/// or its debug record, in a plan or by taking an edit back.
#[test]
fn a_variable_takes_no_name_the_prototype_or_the_record_gives_another() {
    let (p, a) = through_x8(&STORES_TWO, vec![parameter("first"), parameter("second")]);
    let mut o = Overlay::default();
    let refused = |o: &Overlay, var: &str, name: &str| {
        let made = plan(&p, &a, o, &rename(var, None, name), Force::Refuse);
        made.expect_err("a taken name").to_string()
    };
    let make = |o: &mut Overlay, edits: &[Edit]| {
        let made = plan(&p, &a, o, edits, Force::Refuse).expect("planned");
        commit(&p, &a, o, &made).expect("committed");
        made
    };
    let taken = refused(&o, "second", "first");
    assert!(taken.contains("first already names a1"), "{taken}");
    make(&mut o, &rename("second", None, "second"));
    let away = make(&mut o, &rename("second", None, "third"));
    let onto = make(&mut o, &rename("first", None, "second"));
    let back = edit::revert(&p, &a, &o, away.changes()).expect_err("second names a1 now");
    assert!(
        back.to_string().contains("second already names a1"),
        "{back}"
    );
    let changes: Vec<_> = away
        .changes()
        .iter()
        .chain(onto.changes())
        .cloned()
        .collect();
    edit::revert(&p, &a, &o, &changes).expect("both go back");
    let mut o = Overlay::default();
    let proto = Proto::parse("void f(void *self, int other)").expect("a prototype");
    make(&mut o, &[Edit::Proto { entry: TEXT, proto }]);
    let taken = refused(&o, "other", "self");
    assert!(taken.contains("self already names a1"), "{taken}");
    make(&mut o, &rename("other", None, "second"));
}

/// A local the debug information names makes way for a parameter given its
/// name, by a rename or by a prototype, and goes by its slot.
#[test]
fn a_recorded_local_makes_way_for_a_parameter_stated_by_its_name() {
    let (local, off) = filling_local();
    let locals = BTreeMap::from([(off, "count".to_owned())]);
    let (p, a) = debugged(vec![parameter("first")], locals);
    let before = decompile_named(&p, &a, &Overlay::default(), TEXT).expect("a text");
    assert!(
        before.contains("*first)\n") && before.contains("count") && !before.contains(&local),
        "{before}"
    );
    let proto = Proto::parse("void f(void *count)").expect("a prototype");
    let [renamed] = rename("first", None, "count");
    for edit in [renamed, Edit::Proto { entry: TEXT, proto }] {
        let (_, o) = committed((&p, &a), &[edit], VarKey::Param(0));
        let text = decompile_named(&p, &a, &o, TEXT).expect("a text");
        assert!(
            text.contains("*count)\n") && text.contains(&local),
            "{text}"
        );
        let edits = rename(&local, None, "kept");
        let made = plan(&p, &a, &o, &edits, Force::Refuse).expect("planned");
        assert!(
            matches!(made.changes(), [edit::Change::Var(TEXT, VarKey::Slot(at), _)] if *at == off),
            "{:?}",
            made.changes()
        );
    }
}

/// A prototype gives no parameter the name a statement gives a local, and
/// taking one back leaves no parameter the name a local took since.
#[test]
fn a_prototype_shares_no_name_with_a_stated_local() {
    let (local, _) = filling_local();
    let (p, a) = debugged(vec![parameter("first")], BTreeMap::new());
    let make = |o: &mut Overlay, edits: &[Edit]| {
        let made = plan(&p, &a, o, edits, Force::Refuse).expect("planned");
        commit(&p, &a, o, &made).expect("committed");
        made
    };
    let stating = |text: &str| {
        let proto = Proto::parse(text).expect("a prototype");
        [Edit::Proto { entry: TEXT, proto }]
    };
    let mut o = Overlay::default();
    make(&mut o, &rename(&local, None, "count"));
    let edits = stating("void f(void *count)");
    let taken = plan(&p, &a, &o, &edits, Force::Refuse).expect_err("a taken name");
    let holder = format!("count already names {local}");
    assert!(taken.to_string().contains(&holder), "{taken}");
    let mut o = Overlay::default();
    let stated = make(&mut o, &stating("void f(void *self)"));
    let onto = make(&mut o, &rename(&local, None, "first"));
    let back = edit::revert(&p, &a, &o, stated.changes()).expect_err("first names the local now");
    let holder = format!("first already names {local}");
    assert!(back.to_string().contains(&holder), "{back}");
    let both: Vec<_> = [stated.changes(), onto.changes()].concat();
    edit::revert(&p, &a, &o, &both).expect("both go back");
}

/// One list swaps the names of two parameters, and one that leaves them
/// alike is refused at the edit that made them so.
#[test]
fn a_list_of_edits_swaps_two_names() {
    let (p, a) = through_x8(&STORES_TWO, vec![parameter("first"), parameter("second")]);
    let [onto] = rename("first", None, "second");
    let [back] = rename("a2", None, "first");
    let swap = [onto.clone(), back];
    let (named, o) = committed((&p, &a), &swap, VarKey::Param(0));
    assert_eq!(named.as_deref(), Some("second"));
    let text = decompile_named(&p, &a, &o, TEXT).expect("a text");
    assert!(
        text.contains("(void *result, void *second, void *first)\n"),
        "{text}"
    );
    let comment = Edit::Comment {
        at: TEXT,
        text: "later".to_owned(),
    };
    let half = [onto, comment];
    let why = plan(&p, &a, &Overlay::default(), &half, Force::Refuse).expect_err("a taken name");
    let refused = why.downcast_ref::<edit::Refused>().expect("a refused edit");
    assert_eq!(refused.edit, 0);
    assert!(why.to_string().contains("second already names a2"), "{why}");
}

/// A stated `result` is the hidden address only where the text would print
/// that one: at its place, of its type, and no name of a parameter there.
///
/// A `void *result` and a `void` return leave the type open. The reply says
/// what became of it. Neither the function nor its record names a parameter.
#[test]
fn a_stated_result_is_the_hidden_one_only_by_its_place_and_type() {
    let (p, a) = through_x8(&STORES_ONE, Vec::new());
    let (out, own) = ("`result` is left out", "`result` is kept");
    for (line, kept, told) in [
        ("Big (Big *result, int n)", vec!["n"], out),
        ("Big (void *result, void *count)", vec!["count"], out),
        ("void (Big *result, void *count)", vec!["count"], out),
        ("Big (Grid *this, Big *result)", vec!["this"], out),
        ("Big (Foo *result)", vec!["result"], own),
        ("Big (int n, Big *result)", vec!["n", "result"], own),
        ("Big (Foo *result, Big *result_)", vec!["result_"], out),
    ] {
        let edits = [Edit::Proto {
            entry: TEXT,
            proto: Proto::parse(line).expect("a prototype"),
        }];
        let mut o = Overlay::default();
        let made = plan(&p, &a, &o, &edits, Force::Refuse).expect("planned");
        let Some(Line::Stated { would, done }) = made.lines().first() else {
            panic!("{line}: {:?}", made.lines());
        };
        for said in [would, done] {
            assert!(said.contains(told), "{line}: {said}");
        }
        commit(&p, &a, &mut o, &made).expect("committed");
        let stated = o.prototypes.get(&TEXT).expect("stated");
        let names = stated.params.iter().map(|q| q.name.as_str());
        assert!(names.eq(kept), "{line}: {}", stated.spell());
    }
}

/// States the signature line of [`TEXT`]'s function twice and checks that the
/// text prints it again each time.
///
/// # Arguments
///
/// * `(p, a)` - The program and its analysis.
/// * `end` - What the line ends with.
///
/// # Panics
///
/// When a line prints otherwise.
#[expect(clippy::expect_used, reason = "a refused edit fails the test")]
fn stated_again((p, a): &(Program, Analysis), end: &str) {
    let mut o = Overlay::default();
    let line = |o: &Overlay| {
        let text = decompile_named(p, a, o, TEXT).expect("a text");
        let line = text
            .lines()
            .find_map(|l| l.trim().strip_prefix("// signature: "));
        line.expect("a signature").to_owned()
    };
    let first = line(&o);
    assert!(first.ends_with(end), "{first}");
    for _ in 0..2 {
        let edits = [Edit::Proto {
            entry: TEXT,
            proto: Proto::parse(&line(&o)).expect("a prototype"),
        }];
        let made = plan(p, a, &o, &edits, Force::Refuse).expect("planned");
        commit(p, a, &mut o, &made).expect("committed");
        assert_eq!(line(&o), first);
    }
}

/// A debug name several variables share is the lowest slot's, else the first
/// parameter's, in the view and by the edit path.
///
/// The image is [`filling`]'s, whose code reads one parameter.
#[test]
fn a_debug_name_variables_share_is_the_first_one_s() {
    let off = filling_local().1;
    let parameters = || {
        vec![
            borer_engine::dwarf::Parameter {
                name: "shared".to_owned(),
                type_name: Some("void *".to_owned()),
            };
            2
        ]
    };
    let slots = |at: &[i64]| at.iter().map(|&at| (at, "shared".to_owned())).collect();
    for (parameters, locals, key) in [
        (parameters(), slots(&[]), VarKey::Param(0)),
        (parameters(), slots(&[off]), VarKey::Slot(off)),
        (Vec::new(), slots(&[off - 8, off]), VarKey::Slot(off - 8)),
    ] {
        let (p, a) = debugged(parameters, locals);
        let v = view(&p, &a, &Overlay::default(), TEXT).expect("a view");
        let want = Ref::Variable {
            function: TEXT,
            name: "shared".into(),
            key: Some(key),
        };
        let mut links = tokens(&v).into_iter().filter(|(_, w, ..)| w == "shared");
        let first = links.next().and_then(|(.., link)| link);
        assert_eq!(first, Some(want.clone()), "{}", v.spell());
        assert!(links.all(|(.., link)| link.as_ref() == Some(&want)));
        let edits = rename("shared", None, "renamed");
        let (named, _) = committed((&p, &a), &edits, key);
        assert_eq!(named.as_deref(), Some("renamed"));
    }
}

/// A parameter only the debug information names renames through the edit path.
///
/// It links with its position, and renaming it by that name states it in
/// the overlay; under a stated prototype, whose names the text spells
/// instead, the debug name names nothing.
///
/// The image is [`filling`]'s, its one parameter named `inbound` by a
/// hand-built debug record.
#[test]
fn a_debug_named_parameter_renames_through_the_edit_path() {
    let inbound = borer_engine::dwarf::Parameter {
        name: "inbound".to_owned(),
        type_name: None,
    };
    let (p, a) = debugged(vec![inbound], BTreeMap::new());
    let o = Overlay::default();
    let text = decompile_named(&p, &a, &o, TEXT).expect("a text");
    let v = view(&p, &a, &o, TEXT).expect("a view");
    let want = Ref::Variable {
        function: TEXT,
        name: "inbound".into(),
        key: Some(VarKey::Param(0)),
    };
    let links: Vec<Option<Ref>> = tokens(&v)
        .into_iter()
        .filter(|(_, w, ..)| w == "inbound")
        .map(|(.., link)| link)
        .collect();
    assert!(
        !links.is_empty() && links.iter().all(|l| *l == Some(want.clone())),
        "{text}"
    );
    let edits = rename("inbound", None, "outbound");
    let (named, after) = committed((&p, &a), &edits, VarKey::Param(0));
    assert_eq!(named.as_deref(), Some("outbound"));
    let renamed = decompile_named(&p, &a, &after, TEXT).expect("a text");
    assert!(
        renamed.contains("outbound") && !renamed.contains("inbound"),
        "{renamed}"
    );
    let mut prototyped = o;
    let proto = Proto::parse("uint64_t filler(uint64_t z)").expect("a prototype");
    prototyped.prototypes.insert(TEXT, proto);
    assert!(plan(&p, &a, &prototyped, &edits, Force::Refuse).is_err());
}

/// A debug local spelled like an unnamed field (`field_0x8`) is that
/// local to the edit path, not a field of the function's class: naming it
/// states the variable.
#[test]
fn a_debug_local_spelled_as_a_field_renames_the_local() {
    let (_, off) = filling_local();
    let (p, a) = debugged(Vec::new(), BTreeMap::from([(off, "field_0x8".to_owned())]));
    let edits = rename("field_0x8", Some(8), "filled");
    let (named, after) = committed((&p, &a), &edits, VarKey::Slot(off));
    assert_eq!(named.as_deref(), Some("filled"));
    assert!(after.fields.is_empty());
}
