//! `borer://decoded` over hand-built images.
//!
//! A single-byte XOR decoder and a rolling-key decoder, each called from
//! five sites with planted ciphertext, recover all ten strings with their
//! sites; a `memcpy`-like copier called the same way yields nothing; and a
//! decoder fed a runaway length is stopped by the step budget; a read past
//! its request's deadline runs none and keeps nothing.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use borer_engine::analysis::render::decoded_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::cancel::Cancel;
use borer_engine::program::{Arch, Program, Section};

/// Where data is linked.
const DATA: u64 = 0x2000;

/// An in-place single-byte XOR decoder: `rcx` buffer, `rdx` length, key
/// `0x5a`.
const XOR_DECODE: &[u8] = &[
    0x48, 0x85, 0xd2, // ASM: test rdx, rdx
    0x74, 0x15, // ASM: je ret
    0x45, 0x31, 0xc0, // ASM: xor r8d, r8d
    0x42, 0x8a, 0x04, 0x01, // ASM: mov al, [rcx+r8]
    0x34, 0x5a, // ASM: xor al, 0x5a
    0x42, 0x88, 0x04, 0x01, // ASM: mov [rcx+r8], al
    0x49, 0xff, 0xc0, // ASM: inc r8
    0x49, 0x39, 0xd0, // ASM: cmp r8, rdx
    0x72, 0xee, // ASM: jb loop
    0xc3, // ASM: ret
];

/// An in-place rolling-key decoder: `rcx` buffer, `rdx` length, key `0x11`
/// stepping by `0x07` each byte.
const ROLL_DECODE: &[u8] = &[
    0x48, 0x85, 0xd2, // ASM: test rdx, rdx
    0x74, 0x1d, // ASM: je ret
    0x45, 0x31, 0xc0, // ASM: xor r8d, r8d
    0x41, 0xb1, 0x11, // ASM: mov r9b, 0x11
    0x42, 0x8a, 0x04, 0x01, // ASM: mov al, [rcx+r8]
    0x44, 0x30, 0xc8, // ASM: xor al, r9b
    0x42, 0x88, 0x04, 0x01, // ASM: mov [rcx+r8], al
    0x41, 0x80, 0xc1, 0x07, // ASM: add r9b, 0x07
    0x49, 0xff, 0xc0, // ASM: inc r8
    0x49, 0x39, 0xd0, // ASM: cmp r8, rdx
    0x72, 0xe9, // ASM: jb loop
    0xc3, // ASM: ret
];

/// A `memcpy`-like copier: `rcx` destination, `rdx` source, `r8` length.
const COPY: &[u8] = &[
    0x4d, 0x85, 0xc0, // ASM: test r8, r8
    0x74, 0x13, // ASM: je ret
    0x45, 0x31, 0xc9, // ASM: xor r9d, r9d
    0x42, 0x8a, 0x04, 0x0a, // ASM: mov al, [rdx+r9]
    0x42, 0x88, 0x04, 0x09, // ASM: mov [rcx+r9], al
    0x49, 0xff, 0xc1, // ASM: inc r9
    0x4d, 0x39, 0xc1, // ASM: cmp r9, r8
    0x72, 0xf0, // ASM: jb loop
    0xc3, // ASM: ret
];

/// Emits `mov ecx, rcx; mov edx, rdx; call target` into `code`, the bytes
/// so far placed at `base`, computing the call displacement.
fn site2(code: &mut Vec<u8>, base: u64, rcx: u32, rdx: u32, target: u64) {
    code.push(0xb9);
    code.extend(rcx.to_le_bytes());
    code.push(0xba);
    code.extend(rdx.to_le_bytes());
    emit_call(code, base, target);
}

/// Emits `mov ecx, rcx; mov edx, rdx; mov r8d, r8; call target`.
fn site3(code: &mut Vec<u8>, base: u64, rcx: u32, rdx: u32, r8: u32, target: u64) {
    code.push(0xb9);
    code.extend(rcx.to_le_bytes());
    code.push(0xba);
    code.extend(rdx.to_le_bytes());
    code.extend([0x41, 0xb8]);
    code.extend(r8.to_le_bytes());
    emit_call(code, base, target);
}

/// Emits `call target` (E8 rel32) at the current end of `code`.
fn emit_call(code: &mut Vec<u8>, base: u64, target: u64) {
    code.push(0xe8);
    let next = base + u64::try_from(code.len()).expect("small") + 4;
    let disp = i64::try_from(target).expect("va") - i64::try_from(next).expect("va");
    code.extend(i32::try_from(disp).expect("near call").to_le_bytes());
}

/// Places `body` at `va` in `bytes` and records its function range; the
/// image maps each section at a file offset equal to its address.
fn place(bytes: &mut [u8], ranges: &mut Vec<(u64, u64)>, va: u64, body: &[u8]) {
    data(bytes, va, body);
    ranges.push((va, va + u64::try_from(body.len()).expect("small")));
}

/// Writes `payload` into the image at the offset equal to `va`.
fn data(bytes: &mut [u8], va: u64, payload: &[u8]) {
    let off = usize::try_from(va).expect("va");
    bytes[off..off + payload.len()].copy_from_slice(payload);
}

/// Returns an image of `bytes` with `.text` at `0x1000` and writable
/// `.data` at `0x2000`, a page each, its functions at `ranges`.
fn image(bytes: Vec<u8>, ranges: Vec<(u64, u64)>) -> Program {
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x1000, false, true),
            Section::mapped(".data", 0x2000, 0x2000, 0x1000, true, false),
        ],
    );
    p.function_ranges = ranges;
    p
}

/// The five plaintexts a decoder of `tag` hides.
fn plaintexts(tag: &str) -> Vec<String> {
    (1..=5)
        .map(|i| format!("http://{tag}{i}.test/c2"))
        .collect()
}

/// An image with an XOR decoder, a rolling-key decoder and a copier, each
/// called from five sites, with the ciphertext each site decodes planted.
fn decoders_image() -> Program {
    let mut bytes = vec![0xccu8; 0x3000];
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    place(&mut bytes, &mut ranges, 0x1000, XOR_DECODE);
    place(&mut bytes, &mut ranges, 0x1100, ROLL_DECODE);
    place(&mut bytes, &mut ranges, 0x1200, COPY);

    let xor = plaintexts("xor");
    let mut caller = Vec::new();
    for (i, text) in xor.iter().enumerate() {
        let at = DATA + u64::try_from(i).expect("fits") * 0x20;
        let ct: Vec<u8> = text.bytes().map(|b| b ^ 0x5a).collect();
        data(&mut bytes, at, &ct);
        let len = u32::try_from(text.len()).expect("fits");
        site2(
            &mut caller,
            0x1300,
            u32::try_from(at).expect("fits"),
            len,
            0x1000,
        );
    }
    caller.push(0xc3);
    place(&mut bytes, &mut ranges, 0x1300, &caller);

    let roll = plaintexts("roll");
    let mut caller = Vec::new();
    for (i, text) in roll.iter().enumerate() {
        let at = 0x2100 + u64::try_from(i).expect("fits") * 0x20;
        let ct: Vec<u8> = text
            .bytes()
            .enumerate()
            .map(|(j, b)| {
                b ^ (0x11u8.wrapping_add(0x07u8.wrapping_mul(u8::try_from(j).expect("fits"))))
            })
            .collect();
        data(&mut bytes, at, &ct);
        let len = u32::try_from(text.len()).expect("fits");
        site2(
            &mut caller,
            0x1500,
            u32::try_from(at).expect("fits"),
            len,
            0x1100,
        );
    }
    caller.push(0xc3);
    place(&mut bytes, &mut ranges, 0x1500, &caller);

    let copy = plaintexts("copy");
    let mut caller = Vec::new();
    for (i, text) in copy.iter().enumerate() {
        let src = 0x2500 + u64::try_from(i).expect("fits") * 0x20;
        let dst = 0x2700 + u64::try_from(i).expect("fits") * 0x20;
        data(&mut bytes, src, text.as_bytes());
        let len = u32::try_from(text.len()).expect("fits");
        site3(
            &mut caller,
            0x1700,
            u32::try_from(dst).expect("fits"),
            u32::try_from(src).expect("fits"),
            len,
            0x1200,
        );
    }
    caller.push(0xc3);
    place(&mut bytes, &mut ranges, 0x1700, &caller);

    image(bytes, ranges)
}

/// Both decoders recover all ten strings with their call sites, and the
/// copier yields none.
#[test]
fn decoders_recover_their_strings_and_the_copier_none() {
    let p = decoders_image();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let out = decoded_tsv(&p, &a, &o, "").expect("decoded");
    for text in plaintexts("xor").iter().chain(&plaintexts("roll")) {
        assert!(out.contains(text), "missing {text}\n{out}");
    }
    for text in plaintexts("copy") {
        assert!(!out.contains(&text), "copier string listed: {text}\n{out}");
    }
    assert!(out.contains("# 10 decoded strings"), "{out}");
    let row = |text: &str| {
        out.lines()
            .find(|l| l.contains(text))
            .unwrap_or_default()
            .to_owned()
    };
    assert!(
        row("http://xor1.test/c2").ends_with("0x130a in sub_1300"),
        "{out}"
    );
    assert!(
        row("http://roll1.test/c2").ends_with("0x150a in sub_1500"),
        "{out}"
    );
}

/// The listing is byte-identical across two runs.
#[test]
fn the_listing_is_deterministic() {
    let p = decoders_image();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    assert_eq!(
        decoded_tsv(&p, &a, &o, "").expect("decoded"),
        decoded_tsv(&p, &a, &o, "").expect("decoded")
    );
}

/// A filter narrows by text, `limit=` pages with a line naming the next
/// page, and a count that is not one is refused.
#[test]
fn the_listing_filters_and_pages() {
    let p = decoders_image();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let roll = decoded_tsv(&p, &a, &o, "roll").expect("decoded");
    assert!(roll.starts_with("# 5 decoded strings"), "{roll}");
    assert!(!roll.contains("xor"), "{roll}");
    let page = decoded_tsv(&p, &a, &o, "limit=2").expect("decoded");
    assert!(page.contains("# showing 2 of 10 from 0"), "{page}");
    assert!(
        page.contains("# 8 more; borer://decoded/limit=2,offset=2 for the next page"),
        "{page}"
    );
    let bad = decoded_tsv(&p, &a, &o, "offset=x").expect_err("not a count");
    assert!(bad.contains("offset="), "{bad}");
}

/// A decoder fed a runaway length is bounded by the step budget and lists
/// nothing: the region it reads decodes to non-printable bytes.
#[test]
fn a_runaway_length_is_bounded_by_the_budget() {
    const SPAN: usize = 0x40000;
    let mut bytes = vec![0xccu8; 0x2000 + SPAN];
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    place(&mut bytes, &mut ranges, 0x1000, XOR_DECODE);
    for b in bytes.iter_mut().skip(0x2000) {
        *b = 0x5a;
    }
    let mut caller = Vec::new();
    for _ in 0..3 {
        site2(&mut caller, 0x1300, 0x2000, 0xffff_ffff, 0x1000);
    }
    caller.push(0xc3);
    place(&mut bytes, &mut ranges, 0x1300, &caller);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x1000, false, true),
            Section::mapped(
                ".data",
                0x2000,
                0x2000,
                u64::try_from(SPAN).expect("fits"),
                true,
                false,
            ),
        ],
    );
    p.function_ranges = ranges;
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let out = decoded_tsv(&p, &a, &o, "").expect("decoded");
    assert!(out.contains("# 0 decoded strings"), "{out}");
}

/// Once the site runs are spent, no later candidate's callers are
/// decompiled.
///
/// Five XOR decoders called 32 times each from one function,
/// every call passing a data pointer, spend all 160 runs, and a sixth
/// candidate called three times from a function of its own leaves that
/// function undecompiled. The header says the runs were spent and the
/// candidate left.
#[test]
fn a_spent_budget_decompiles_no_further_caller() {
    let mut bytes = vec![0xccu8; 0x3000];
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    for d in 0..6u64 {
        place(&mut bytes, &mut ranges, 0x1000 + d * 0x20, XOR_DECODE);
    }
    let mut busy = Vec::new();
    for d in 0..5u64 {
        for _ in 0..32 {
            busy.push(0xb9);
            busy.extend(u32::try_from(DATA).expect("fits").to_le_bytes());
            emit_call(&mut busy, 0x1100, 0x1000 + d * 0x20);
        }
    }
    busy.push(0xc3);
    place(&mut bytes, &mut ranges, 0x1100, &busy);
    let mut late = Vec::new();
    for _ in 0..3 {
        late.push(0xb9);
        late.extend(u32::try_from(DATA).expect("fits").to_le_bytes());
        emit_call(&mut late, 0x1a00, 0x10a0);
    }
    late.push(0xc3);
    place(&mut bytes, &mut ranges, 0x1a00, &late);
    let p = image(bytes, ranges);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let out = decoded_tsv(&p, &a, &o, "").expect("decoded");
    assert!(
        out.starts_with(
            "# 0 decoded strings from 5 decoders run at 160 call sites; 5 of 6 candidates read (1 candidate once 160 runs were spent)\n"
        ),
        "{out}"
    );
    assert_eq!(a.derived.held("plain_text"), 1, "{out}");
}

/// Returns an image whose XOR decoder at `0x1000` is called once from each
/// of 250 functions, each passing a buffer and the length 5, with `hello`
/// encrypted at `0x3000`.
///
/// # Arguments
///
/// * `first` - The buffer the first 200 callers pass.
/// * `rest` - The buffer the last 50 pass.
/// * `also` - A function the last 50 call as well, a `ret` placed at it.
fn called_from_250(first: u32, rest: u32, also: Option<u64>) -> Program {
    let mut bytes = vec![0xccu8; 0x4000];
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    place(&mut bytes, &mut ranges, 0x1000, XOR_DECODE);
    data(&mut bytes, 0x3000, &b"hello".map(|b| b ^ 0x5a));
    if let Some(at) = also {
        place(&mut bytes, &mut ranges, at, &[0xc3]); // ASM: ret
    }
    for i in 0..250u64 {
        let at = 0x1100 + i * 0x18;
        let mut caller = Vec::new();
        site2(
            &mut caller,
            at,
            if i < 200 { first } else { rest },
            5,
            0x1000,
        );
        if let Some(target) = also.filter(|_| i >= 200) {
            emit_call(&mut caller, at, target);
        }
        caller.push(0xc3);
        place(&mut bytes, &mut ranges, at, &caller);
    }
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x2000, false, true),
            Section::mapped(".data", 0x3000, 0x3000, 0x1000, true, false),
        ],
    );
    p.function_ranges = ranges;
    p
}

/// Past the first 200 callers of a decoder the rest are not decompiled, and
/// the header counts them and the call sites they hold.
///
/// One XOR decoder called once from each of 250 functions: 200 are read,
/// 32 of their sites run, and the 50 callers left are named with their 50
/// sites.
#[test]
fn callers_past_the_cap_are_counted_with_their_sites() {
    let p = called_from_250(0x3000, 0x3000, None);
    let a = Analysis::compute(&p);
    let out = decoded_tsv(&p, &a, &Overlay::default(), "").expect("decoded");
    assert!(
        out.lines().next().is_some_and(|l| l.ends_with(
            " run at 32 call sites; 200 of 250 callers read (50 callers past the first 200 of \
             each); 32 of 250 call sites read (50 call sites in callers not read, 168 call \
             sites past the first 32 of each)"
        )),
        "{out}"
    );
}

/// A candidate dropped as no decoder still counts the callers each bound
/// left unread, since a caller not read may pass the data pointer.
///
/// The first 200 callers of [`called_from_250`] pass the length 5 for
/// their buffer and the last 50, past the cap, a `.data` pointer: the
/// candidate is dropped, and the first line says 50 callers went unread
/// with their 50 call sites.
#[test]
fn a_candidate_dropped_counts_the_callers_left_unread() {
    let p = called_from_250(5, 0x3000, None);
    let a = Analysis::compute(&p);
    let out = decoded_tsv(&p, &a, &Overlay::default(), "").expect("decoded");
    let first = out.lines().next().unwrap_or_default();
    assert!(
        first.starts_with("# 0 decoded strings from 0 decoders run at 0 call sites;"),
        "{out}"
    );
    assert!(first.contains("50 callers past the first 200"), "{out}");
    assert!(first.contains("50 call sites in callers not read"), "{out}");
}

/// A caller one candidate's cap leaves unread is counted unread though
/// another candidate reads it, so the callers line agrees with the call
/// sites line.
///
/// The decoder's last 50 callers, past its cap of 200, also call a `ret`
/// at `0x1080`, whose read decompiles them.
#[test]
fn a_caller_one_cap_leaves_is_unread_though_another_reads_it() {
    let p = called_from_250(0x3000, 0x3000, Some(0x1080));
    let a = Analysis::compute(&p);
    let out = decoded_tsv(&p, &a, &Overlay::default(), "").expect("decoded");
    let first = out.lines().next().unwrap_or_default();
    assert!(
        first.contains("; 200 of 250 callers read (50 callers past the first 200 of each);"),
        "{out}"
    );
    assert!(first.contains("50 call sites in callers not read"), "{out}");
}

/// A caller of several candidates counts once among their callers.
///
/// One function of 4,098 blocks, too large to decompile, calls each of
/// three candidates three times: the first line counts one caller unread,
/// not three.
#[test]
fn a_caller_of_three_candidates_counts_once() {
    let mut bytes = vec![0xccu8; 0x8000];
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    let candidates = [0x1000u64, 0x1010, 0x1020];
    for &at in &candidates {
        place(&mut bytes, &mut ranges, at, &[0xc3]); // ASM: ret
    }
    let caller = 0x1100;
    let mut body = [0x85u8, 0xc0, 0x74, 0x02, 0xff, 0xc1, 0xff, 0xc0].repeat(2049); // ASM: test eax, eax; je +2; inc ecx; inc eax
    for _ in 0..3 {
        for &at in &candidates {
            emit_call(&mut body, caller, at);
        }
    }
    body.push(0xc3); // ASM: ret
    place(&mut bytes, &mut ranges, caller, &body);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x6000, false, true),
            Section::mapped(".data", 0x7000, 0x7000, 0x1000, true, false),
        ],
    );
    p.function_ranges = ranges;
    let a = Analysis::compute(&p);
    let out = decoded_tsv(&p, &a, &Overlay::default(), "").expect("decoded");
    let first = out.lines().next().unwrap_or_default();
    assert!(
        first.contains("; 0 of 1 caller read (1 caller over 32768 instructions or 4096 blocks);"),
        "{out}"
    );
}

/// Two decoders each called from 40 sites run 32 sites of each, and the
/// first line states the per-decoder cap as such: 64 sites read is not
/// past a cap of 32.
#[test]
fn a_per_decoder_cap_is_stated_per_decoder() {
    let mut bytes = vec![0xccu8; 0x3000];
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    for (decoder, caller) in [(0x1000u64, 0x1100u64), (0x1020, 0x1400)] {
        place(&mut bytes, &mut ranges, decoder, XOR_DECODE);
        let mut body = Vec::new();
        for _ in 0..40 {
            site2(
                &mut body,
                caller,
                u32::try_from(DATA).expect("fits"),
                5,
                decoder,
            );
        }
        body.push(0xc3);
        place(&mut bytes, &mut ranges, caller, &body);
    }
    let p = image(bytes, ranges);
    let a = Analysis::compute(&p);
    let out = decoded_tsv(&p, &a, &Overlay::default(), "").expect("decoded");
    assert!(
        out.lines().next().is_some_and(|l| l.ends_with(
            " from 2 decoders run at 64 call sites; 64 of 80 call sites read (16 call sites past \
             the first 32 of each)"
        )),
        "{out}"
    );
}

/// A read whose request's deadline has passed runs no decoder and keeps
/// nothing: the same analysis then recovers every string, as a fresh one
/// does.
#[test]
fn a_cancelled_read_recovers_nothing_and_keeps_nothing() {
    let p = decoders_image();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let flag = Cancel::new();
    flag.raise();
    let cut = flag.within(|| decoded_tsv(&p, &a, &o, "").expect("decoded"));
    assert!(
        cut.starts_with("# 0 decoded strings from 0 decoders"),
        "{cut}"
    );
    let whole = decoded_tsv(&p, &a, &o, "").expect("decoded");
    assert!(whole.contains("# 10 decoded strings"), "{whole}");
    assert_eq!(
        whole,
        decoded_tsv(&p, &Analysis::compute(&p), &o, "").expect("decoded")
    );
}
