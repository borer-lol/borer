//! The Itanium LSDA reader: `.eh_frame` FDEs whose CIE names an `L`
//! encoding carry each function's call-site table, and its landing pads are
//! walked as the function's own code.

use crate::lsda_image::{EH, FUNC, LSDA, PAD, throwing};
use borer_engine::analysis::Analysis;

/// The FDE's LSDA pointer names the table, and its call sites come back as
/// facts: the guarded ranges, the shared landing pad, and what each pad
/// catches through its action chain.
///
/// # Panics
///
/// When the sites do not come back exactly as the table states them.
#[test]
fn the_lsda_call_sites_come_back_as_facts() {
    let p = throwing(true);
    let a = Analysis::compute(&p);
    let sites = a
        .throw_sites
        .get(&FUNC)
        .unwrap_or_else(|| panic!("no sites for {FUNC:#x}: {:?}", a.throw_sites));
    assert_eq!(sites.len(), 2, "{sites:?}");
    assert_eq!(sites[0].start, FUNC, "{sites:?}");
    assert_eq!(sites[0].end, FUNC + 0x10, "{sites:?}");
    assert_eq!(sites[0].landing_pad, Some(PAD), "{sites:?}");
    assert_eq!(sites[0].catches, ["foo::Bar"], "{sites:?}");
    assert!(
        sites[0].cleanup,
        "the chain's second entry cleans up: {sites:?}"
    );
    assert_eq!(sites[1].start, FUNC + 0x10, "{sites:?}");
    assert_eq!(sites[1].catches, Vec::<String>::new(), "{sites:?}");
    assert!(!sites[1].cleanup, "{sites:?}");
}

/// A landing pad is a label no instruction reaches, so discovery walks it as
/// the function's own root: the pad's code is a block of the function.
///
/// # Panics
///
/// When the pad is not discovered as code.
#[test]
fn a_landing_pad_is_walked_as_the_function_s_code() {
    let p = throwing(true);
    let a = Analysis::compute(&p);
    let f = a
        .function(FUNC)
        .unwrap_or_else(|| panic!("the function was not found"));
    assert!(
        f.blocks.iter().any(|b| b.start <= PAD && PAD < b.end),
        "the pad {PAD:#x} is no block of the function: {:?}",
        f.blocks
    );
}

/// A CIE without the `L` augmentation leaves its FDE with no LSDA, and a
/// program without `.eh_frame` answers no sites at all.
///
/// # Panics
///
/// When sites appear where the file carries none.
#[test]
fn no_lsda_augmentation_names_no_sites() {
    let mut p = throwing(true);
    let aug = 0x100 + 4 + 4 + 1;
    assert_eq!(p.bytes[aug], b'z');
    assert_eq!(p.bytes[aug + 2], b'L');
    p.bytes[aug + 2] = 0x00;
    let a = Analysis::compute(&p);
    assert!(a.throw_sites.is_empty(), "{:?}", a.throw_sites);
    let stripped = throwing(false);
    let a = Analysis::compute(&stripped);
    assert!(a.throw_sites.is_empty(), "{:?}", a.throw_sites);
}

/// A table whose landing pad leaves executable code is refused whole: none
/// of its sites are reported, the absence of facts over a guess.
///
/// # Panics
///
/// When a broken table still yields sites.
#[test]
fn a_landing_pad_outside_code_refuses_the_table() {
    let mut p = throwing(true);
    let lsda_off = 0x100 + usize::try_from(LSDA - EH).expect("fits");
    let table_body = lsda_off + 4 + 1;
    let pad_field = table_body + 2;
    assert_eq!(p.bytes[pad_field], 0x40, "the pad field moved");
    let text_len = p
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .expect("the text section")
        .file_size;
    let total = text_len + 0x8000;
    let mut v = total;
    let mut uleb = Vec::new();
    loop {
        let mut b = u8::try_from(v & 0x7f).expect("fits");
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        uleb.push(b);
        if v == 0 {
            break;
        }
    }
    let eh = p
        .sections
        .iter_mut()
        .find(|s| s.name == ".eh_frame")
        .expect("the eh_frame section");
    let extra = uleb.len() as u64;
    eh.vsize += extra;
    eh.file_size += extra;
    p.bytes.resize(
        usize::try_from(eh.file_off.0 + eh.file_size).expect("fits"),
        0,
    );
    for (k, b) in uleb.iter().enumerate() {
        p.bytes[pad_field + k] = *b;
    }
    let a = Analysis::compute(&p);
    assert!(a.throw_sites.is_empty(), "{:?}", a.throw_sites);
}

/// The summary carries what a function's throw sites catch, where a reader
/// looks first.
///
/// # Panics
///
/// When the throws line is missing or wrong.
#[test]
fn the_summary_says_what_the_throw_sites_catch() {
    let p = throwing(true);
    let a = Analysis::compute(&p);
    let s = borer_engine::analysis::render::function_summary(
        &p,
        &a,
        &borer_engine::analysis::Overlay::default(),
        FUNC,
    )
    .unwrap_or_else(|| panic!("no summary for {FUNC:#x}"));
    assert!(
        s.contains("throws:   2 throw sites catch foo::Bar and clean up\n"),
        "{s}"
    );
}
