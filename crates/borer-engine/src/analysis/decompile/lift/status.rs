//! The float compare whose outcome waits in the status word.

use super::*;

/// What the last float compare left in a status word an instruction moves
/// into the flags: the x87 one's `fnstsw ax` and `sahf`, the VFP one's
/// `vmrs`.
#[derive(Debug, Clone, PartialEq)]
pub(in crate::analysis::decompile) struct Status {
    /// The flags the outcome becomes.
    pub flags: Flags,
    /// An instruction has read the outcome on every path here. Compilers
    /// read one once, so nothing is written for the sake of a second read.
    pub read: bool,
}

impl Status {
    /// Returns the outcome of a compare nothing has read.
    ///
    /// # Arguments
    ///
    /// * `flags` - The flags it becomes.
    pub(in crate::analysis::decompile) fn new(flags: Flags) -> Self {
        Self { flags, read: false }
    }

    /// Joins the status words of two paths.
    ///
    /// # Arguments
    ///
    /// * `other` - The other path's.
    ///
    /// # Returns
    ///
    /// `None` when the paths compared different values.
    pub(super) fn meet(self, other: &Self) -> Option<Self> {
        let read = self.read && other.read;
        (self.flags == other.flags).then_some(Self { read, ..self })
    }
}

impl Env {
    /// Reads the status word's outcome, and notes that it was read.
    ///
    /// # Returns
    ///
    /// The flags it becomes, `None` when the compare is not known.
    pub(in crate::analysis::decompile) fn read_status(&mut self) -> Option<Flags> {
        let status = self.status.as_mut()?;
        status.read = true;
        Some(status.flags.clone())
    }
}
