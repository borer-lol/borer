//! One function's body as the return facts read it: its blocks by start,
//! their predecessors and their instructions, each worked out once however
//! many facts ask.

use std::cell::OnceCell;
use std::collections::BTreeMap;

use crate::analysis::Function;
use crate::analysis::call_returns::{block_index, preds};
use crate::analysis::functions::{decode_block, helpers};
use crate::isa::x86::Instruction;
use crate::program::Program;

/// A function's body, read as the questions about it need it.
pub(super) struct Body<'a> {
    /// The image the function is decoded from.
    program: &'a Program,
    /// Decode width, 32 or 64.
    bitness: u32,
    /// The function.
    pub(super) f: &'a Function,
    /// Block start to its index in the function's blocks.
    index: OnceCell<BTreeMap<u64, usize>>,
    /// The predecessor indices of every block.
    preds: OnceCell<Vec<Vec<usize>>>,
    /// The instructions of the blocks decoded so far.
    code: OnceCell<Vec<OnceCell<Vec<Instruction>>>>,
}

impl<'a> Body<'a> {
    /// Returns the body with nothing read yet.
    ///
    /// # Arguments
    ///
    /// * `program` - The image the function is decoded from.
    /// * `bitness` - 32 or 64.
    /// * `f` - The function.
    pub(super) fn new(program: &'a Program, bitness: u32, f: &'a Function) -> Self {
        Body {
            program,
            bitness,
            f,
            index: OnceCell::new(),
            preds: OnceCell::new(),
            code: OnceCell::new(),
        }
    }

    /// Returns block starts to their indices in the function's blocks.
    pub(super) fn index(&self) -> &BTreeMap<u64, usize> {
        self.index.get_or_init(|| block_index(self.f))
    }

    /// Returns where the function jumps on a mismatch when it is a
    /// stack-cookie check ([`helpers::cookie_failure`]).
    pub(super) fn cookie_failure(&self) -> Option<u64> {
        helpers::cookie_failure(self.program, self.bitness, self.f.entry)
    }

    /// Tells whether a callee jumps by way of the return address
    /// ([`helpers::replaces_return`]).
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee's entry.
    pub(super) fn replaces_return(&self, callee: u64) -> bool {
        helpers::replaces_return(self.program, self.bitness, callee)
    }

    /// Returns the predecessor indices of every block, in the order the
    /// successor lists name them.
    pub(super) fn preds(&self) -> &[Vec<usize>] {
        self.preds.get_or_init(|| preds(self.f, self.index()))
    }

    /// Returns the instructions of a block, decoded the first time it is
    /// asked for.
    ///
    /// # Arguments
    ///
    /// * `b` - Block index; one past the blocks holds none.
    pub(super) fn code(&self, b: usize) -> &[Instruction] {
        let code = self
            .code
            .get_or_init(|| vec![OnceCell::new(); self.f.blocks.len()]);
        code.get(b)
            .zip(self.f.blocks.get(b))
            .map_or(&[], |(code, blk)| {
                code.get_or_init(|| decode_block(self.program, self.bitness, blk))
                    .as_slice()
            })
    }
}

/// A block's instructions and predecessors come back the same however often
/// they are asked for, and a block past the last holds none.
///
/// # Panics
///
/// When a block is decoded again, or its edges are wrong.
#[test]
fn a_block_is_read_once() {
    // ASM: test ecx, ecx; je 0x1005; nop; xor eax, eax; ret
    let program = Program::raw_x64(&[0x85, 0xc9, 0x74, 0x01, 0x90, 0x31, 0xc0, 0xc3]);
    let analysis = crate::analysis::Analysis::compute(&program);
    let body = Body::new(&program, 64, analysis.function(0x1000).expect("entry"));
    let last = body.index()[&0x1005];
    assert_eq!(body.preds()[last], [0, 1]);
    let first_read = body.code(last);
    assert_eq!(first_read.len(), 2);
    assert!(std::ptr::eq(first_read, body.code(last)));
    assert!(body.code(3).is_empty());
}
