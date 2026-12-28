//! The notes of an ELF are searched in time linear in its size.

use std::path::PathBuf;

use borer_engine::program::Program;

use super::elfgen::{self, A, AX, EM_X86_64, ET_EXEC, PROGBITS, Sec};
use super::{assert_scales, put16, put64, serial, timed};

/// Note segments that all name the same zeros cost no more than the file's size.
///
/// Twelve zero bytes read as a note of no name and no contents, and the search for
/// the build id once read all of them again for every segment.
#[test]
fn note_segments_over_the_same_bytes_load_in_linear_time() {
    let _serial = serial();
    /// Bytes of a program header.
    const PHDR: usize = 56;
    /// `PT_NOTE`.
    const NOTE: u8 = 4;
    /// Where the zeros are.
    const ZEROS: u64 = 0x2000;
    assert_scales("note segments", 1_000, 8, 24, |segments| {
        let zeros = 64 * segments;
        let secs = [
            Sec::new(".text", PROGBITS, AX, 0x1000, vec![0xc3; 16]), // ASM: ret
            Sec::new(".rodata", PROGBITS, A, ZEROS, vec![0; zeros]),
        ];
        let mut bytes = elfgen::build(ET_EXEC, EM_X86_64, 0x1000, &secs);
        let mapped = bytes[0x40..0x40 + PHDR].to_vec();
        let mut note = vec![0; PHDR];
        note[0] = NOTE;
        put64(&mut note, 8, ZEROS);
        put64(&mut note, 32, u64::try_from(zeros).expect("fits"));
        let table = u64::try_from(bytes.len()).expect("fits");
        bytes.extend(mapped);
        bytes.extend(note.repeat(segments));
        put64(&mut bytes, 0x20, table);
        put16(&mut bytes, 0x38, u16::try_from(segments + 1).expect("fits"));
        let (loaded, took) = timed(|| Program::from_bytes(PathBuf::from("notes.elf"), bytes));
        let p = loaded.expect("the image loads");
        assert_eq!(p.headers.debug_id, None);
        took
    });
}
