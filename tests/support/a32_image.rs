//! Raw ARM32 images whose instruction sets are marked.

use borer_engine::isa::a32::{Mode, Modes};
use borer_engine::program::{Arch, Program, Section};

/// A routine's code in the instruction set it starts in.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Code<'a> {
    /// A32 words.
    Arm(&'a [u32]),
    /// T32 halfwords.
    Thumb(&'a [u16]),
    /// A32 words that end in T32 code they call, as words of halfword
    /// pairs.
    Mixed {
        /// The words.
        words: &'a [u32],
        /// How many bytes from the start the T32 code begins.
        thumb_from: u64,
    },
}

/// A raw ARM32 image whose only section, at `at`, holds `code`, its
/// instruction sets marked.
///
/// # Arguments
///
/// * `at` - Where the code is placed.
/// * `code` - The code.
pub(crate) fn image(at: u64, code: Code<'_>) -> Program {
    let (bytes, marks): (Vec<u8>, Vec<(u64, Mode)>) = match code {
        Code::Arm(words) => (
            words.iter().flat_map(|w| w.to_le_bytes()).collect(),
            vec![(at, Mode::Arm)],
        ),
        Code::Thumb(halves) => (
            halves.iter().flat_map(|h| h.to_le_bytes()).collect(),
            vec![(at, Mode::Thumb)],
        ),
        Code::Mixed { words, thumb_from } => (
            words.iter().flat_map(|w| w.to_le_bytes()).collect(),
            vec![(at, Mode::Arm), (at + thumb_from, Mode::Thumb)],
        ),
    };
    let len = u64::try_from(bytes.len()).expect("a small image");
    let text = Section::mapped(".text", at, 0, len, false, true);
    let mut p = Program::raw(bytes, Arch::Arm, 0, Some(at), vec![text]);
    p.modes = Modes::from_marks(marks);
    p
}
