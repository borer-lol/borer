//! The bytes of a program read as instructions, strings, hex rows and typed
//! values, and their entropy.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::raw::two_section_program;
use borer_engine::{disasm, entropy, hexdump, strings};

/// `b8 01 00 00 00; c3` decodes as `mov eax,1; ret` with the right lengths and addresses.
#[test]
fn disassemble_known_bytes() {
    let code: &[u8] = &[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let lines = disasm::disassemble(code, 0x1000, 64, 16);
    assert_eq!(lines.len(), 2);
    assert!(lines[0].text.contains("mov") && lines[0].text.contains("eax"));
    assert_eq!(lines[0].bytes.len(), 5);
    assert_eq!(lines[1].text.trim(), "ret");
    assert_eq!(lines[1].va, 0x1005);
}

/// A nop sled stops at the requested instruction count.
#[test]
fn disassemble_respects_max_instrs() {
    let code: &[u8] = &[0x90; 32];
    let lines = disasm::disassemble(code, 0x2000, 64, 3);
    assert_eq!(lines.len(), 3);
    assert!(lines.iter().all(|l| l.text.trim() == "nop"));
}

/// `jmp $` (`eb fe`) renders as a jump.
#[test]
fn disassemble_relative_jump_renders_target() {
    let lines = disasm::disassemble(&[0xeb, 0xfe], 0x3000, 64, 4);
    assert!(lines[0].text.starts_with("jmp"));
}

/// A run of `0xff` bytes decodes invalid somewhere; the sweep continues and
/// every line has text.
#[test]
fn disassemble_invalid_bytes_do_not_stop_the_sweep() {
    let code: &[u8] = &[0xff; 64];
    let lines = disasm::disassemble(code, 0, 64, 64);
    assert!(!lines.is_empty());
    assert!(lines.iter().all(|l| !l.text.is_empty()));
}

/// A NUL-terminated ASCII run is found with its offset, text and length.
#[test]
fn finds_strings() {
    let bytes = b"\x00\x00Hello, borer!\x00\x01";
    let hits = strings::find_strings(bytes, 5);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].off, 2);
    assert_eq!(hits[0].text, "Hello, borer!");
    assert_eq!(hits[0].len, 13);
}

/// Runs shorter than the minimum length are skipped.
#[test]
fn strings_respect_min_len() {
    let bytes = b"abc\x00abcdef\x00";
    let hits = strings::find_strings(bytes, 5);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].text, "abcdef");
}

/// Returns the UTF-16LE runs of a file no section maps, texts included.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `min_len` - Shortest run kept, in characters.
fn wide_hits(bytes: &[u8], min_len: usize) -> Vec<strings::StringHit> {
    strings::find_wide_spans(&crate::raw::unmapped(bytes), min_len)
        .iter()
        .map(|s| s.hit(bytes))
        .collect()
}

/// A UTF-16LE run is found with its text, offset and code-unit length.
#[test]
fn finds_wide_strings() {
    let bytes = b"\x00\x00a\x00d\x00v\x00a\x00p\x00i\x00\x00\x00";
    let hits = wide_hits(bytes, 5);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].off, 2);
    assert_eq!(hits[0].text, "advapi");
    assert_eq!(hits[0].len, 6);
}

/// A UTF-16LE run abutting an ASCII string does not swallow that string's
/// last character.
///
/// `"rand_s\0"` followed by `L"advapi"` puts a printable byte and a NUL in
/// front of the wide run, which reads as one more code unit and yields
/// `L"sadvapi"`, a DLL name that is not in the data. The run must start
/// after the ASCII terminator.
#[test]
fn wide_strings_do_not_start_on_an_ascii_tail() {
    let bytes = b"rand_s\x00a\x00d\x00v\x00a\x00p\x00i\x00\x00\x00";
    let hits = wide_hits(bytes, 5);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].text, "advapi");
    assert_eq!(hits[0].off, 7);
}

/// A UTF-16LE literal on an aligned offset keeps its first character after
/// a printable byte.
///
/// kernelbase puts `L"Unknown Region"` right after the double 25.4, whose
/// last bytes read `9@`; the ASCII-tail trim took the `U` away and listed
/// the string from its second character, two bytes late.
#[test]
fn an_aligned_wide_literal_keeps_its_first_character() {
    let bytes = b"uH\xbc\xa3)\x16\xc6Affffff9@U\x00n\x00k\x00n\x00o\x00w\x00n\x00\x00\x00";
    let hits = wide_hits(bytes, 5);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].text, "Unknown");
    assert_eq!(hits[0].off, 16);
}

/// A long string's display text is cut, and its whole text still holds
/// what lies past the cut, in either encoding: a filter tested against the
/// cut text missed it.
#[test]
fn a_long_string_keeps_its_whole_text_past_the_display_cut() {
    let mut long = vec![b'a'; 300];
    long.extend_from_slice(b"needle\0");
    let ascii = strings::find_strings(&long, 5);
    assert_eq!(ascii.len(), 1);
    assert!(!ascii[0].text.contains("needle"), "{}", ascii[0].text);
    assert!(ascii[0].full_text(&long).ends_with("needle"));
    let wide: Vec<u8> = long.iter().flat_map(|b| [*b, 0]).collect();
    let utf16 = wide_hits(&wide, 5);
    assert_eq!(utf16.len(), 1);
    assert!(utf16[0].full_text(&wide).ends_with("needle"));
    let short = strings::find_strings(b"\0short\0", 5);
    assert_eq!(short[0].full_text(b"\0short\0"), "short");
}

/// Both walks answer what a per-byte state machine answers.
///
/// The data stresses them: runs planted across the eight-byte word
/// boundaries and at the buffer's ends, ASCII tails before wide runs
/// (trimmed by a unit), a wide run straddling word boundaries in both
/// phases, and pseudo-random filler between them.
///
/// # Panics
///
/// When a walk disagrees with the reference walk at any minimum length.
#[test]
fn walks_match_the_per_byte_state_machines() {
    /// Size of the pseudo-random buffer the runs are planted into.
    const LEN: usize = 0x3000;
    let mut x = 0x2545_F491_u32;
    let mut bytes: Vec<u8> = Vec::with_capacity(LEN);
    for _ in 0..LEN {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        bytes.push(borer_engine::num::lo8(u64::from(x)));
    }
    for at in [0, 1, 7, 8, 15, 16, 31, 32, LEN / 2, LEN - 9, LEN - 6] {
        bytes[at..at + 6].copy_from_slice(b"Tail;!");
    }
    for (at, tail) in [(40usize, true), (LEN / 2 + 7, true), (LEN / 2 + 13, false)] {
        let mut p = at;
        if tail {
            bytes[p..p + 4].copy_from_slice(b"abc\x00");
            p += 4;
        }
        for b in b"wide run" {
            bytes[p] = *b;
            bytes[p + 1] = 0;
            p += 2;
        }
    }
    let ascii_ref = |min_len: usize| -> Vec<(u64, usize, String)> {
        let mut hits: Vec<(u64, usize, String)> = Vec::new();
        let mut start: Option<usize> = None;
        for (i, &b) in bytes.iter().enumerate() {
            match (start, strings::printable(b)) {
                (None, true) => start = Some(i),
                (Some(s), false) => {
                    if i - s >= min_len {
                        let text = String::from_utf8_lossy(&bytes[s..i]).to_string();
                        hits.push((s as u64, i - s, text));
                    }
                    start = None;
                }
                (None, false) | (Some(_), true) => {}
            }
        }
        if let Some(s) = start
            && bytes.len() - s >= min_len
        {
            let text = String::from_utf8_lossy(&bytes[s..]).to_string();
            hits.push((s as u64, bytes.len() - s, text));
        }
        hits
    };
    let wide_ref = |min_len: usize| -> Vec<(u64, usize, String)> {
        let mut hits: Vec<(u64, usize, String)> = Vec::new();
        let mut i = 0;
        while i + 1 < bytes.len() {
            let unit = strings::printable(bytes[i]) && bytes[i + 1] == 0;
            let tail = strings::ascii_tail(&bytes[..i], i.is_multiple_of(strings::WIDE_ALIGN));
            if !unit || tail {
                i += 1;
                continue;
            }
            let start = i;
            while i + 1 < bytes.len() && strings::printable(bytes[i]) && bytes[i + 1] == 0 {
                i += 2;
            }
            let len = (i - start) / 2;
            if len >= min_len {
                let raw: Vec<u8> = bytes[start..i].iter().step_by(2).copied().collect();
                hits.push((start as u64, len, String::from_utf8_lossy(&raw).to_string()));
            }
        }
        hits
    };
    for min_len in 1..10 {
        let got: Vec<(u64, usize, String)> = strings::find_strings(&bytes, min_len)
            .iter()
            .map(|h| (h.off, h.len, h.text.clone()))
            .collect();
        let want = ascii_ref(min_len);
        assert_eq!(got, want, "ascii min {min_len}");
        let got: Vec<(u64, usize, String)> = wide_hits(&bytes, min_len)
            .iter()
            .map(|h| (h.off, h.len, h.text.clone()))
            .collect();
        let want = wide_ref(min_len);
        assert_eq!(got, want, "utf16 min {min_len}");
    }
}

/// Shannon entropy is near 0 for constant data and near 8 for a uniform byte cycle.
#[test]
fn entropy_bounds() {
    assert!(entropy::shannon(&[0u8; 1024]) < 0.001);
    let seq: Vec<u8> = (0..=255u8).cycle().take(4096).collect();
    assert!(entropy::shannon(&seq) > 7.9);
}

/// The hexdump shows hex bytes, the ASCII gutter, and a 12-wide `0x` address column.
#[test]
fn hexdump_renders() {
    let s = hexdump::hexdump(b"Hello, borer!", 0x1000);
    assert!(s.contains("48 65 6c 6c 6f"));
    assert!(s.contains("|Hello, borer!|"));
    assert!(s.contains("0x0000001000"));
}

/// Exact reads refuse to spill into the next section or into a section's
/// zero-filled tail; bounded reads stop at the file extent.
#[test]
fn reads_never_cross_a_section_file_extent() {
    let p = two_section_program(vec![0x90; 16], vec![0x41; 8]);
    assert!(p.read_va(0x100c, 4).is_some());
    assert!(
        p.read_va(0x100c, 8).is_none(),
        "read crossed into the next section"
    );
    assert!(p.read_va(0x2008, 1).is_none());
    assert_eq!(p.read_va_upto(0x2004, 100).map(<[u8]>::len), Some(4));
}

/// Typed reads render integers, pointers (with their target), C strings and
/// floats; unmapped addresses fail; kind aliases parse.
#[test]
fn typed_reads() {
    use borer_engine::memory::{Kind, read_values};
    let mut data = Vec::new();
    data.extend_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    data.extend_from_slice(&0x1000u64.to_le_bytes());
    data.extend_from_slice(b"hi there\0");
    data.extend_from_slice(&1.5f32.to_le_bytes());
    let p = two_section_program(vec![0x90; 16], data);
    let v = read_values(&p, 0x2000, Kind::U64, 1).unwrap();
    assert_eq!(v[0].text, "0x1122334455667788");
    let v = read_values(&p, 0x2000, Kind::U8, 3).unwrap();
    assert_eq!(v.len(), 3);
    assert_eq!(v[2].at, 0x2002);
    let v = read_values(&p, 0x2008, Kind::Ptr, 1).unwrap();
    assert_eq!(v[0].target, Some(0x1000));
    let v = read_values(&p, 0x2010, Kind::CStr, 1).unwrap();
    assert_eq!(v[0].text, "\"hi there\" (len 8)");
    let v = read_values(&p, 0x2019, Kind::F32, 1).unwrap();
    assert_eq!(v[0].text, "1.5");
    assert!(read_values(&p, 0x9000, Kind::U8, 1).is_err());
    assert_eq!(Kind::parse("dword"), Some(Kind::U32));
    assert_eq!(Kind::parse("nonsense"), None);
}
