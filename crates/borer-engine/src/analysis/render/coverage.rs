//! How much of a capped read was done: what it was offered, and how many
//! each bound left unread, written one way by every reader that caps its
//! work.

use std::fmt;
use std::marker::PhantomData;

use crate::text::plural;

/// What a [`Coverage`] counts, so a count of one thing cannot be added to
/// a coverage of another.
pub(super) trait Noun {
    /// The noun, singular.
    const ONE: &'static str;
}

/// Functions calling a callee.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Caller {}

impl Noun for Caller {
    const ONE: &'static str = "caller";
}

/// Call instructions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Site {}

impl Noun for Site {
    const ONE: &'static str = "call site";
}

/// Functions examined as a decoder.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Candidate {}

impl Noun for Candidate {
    const ONE: &'static str = "candidate";
}

/// Names a call passes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Name {}

impl Noun for Name {
    const ONE: &'static str = "name";
}

/// Why a capped read left some unread.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cause {
    /// Past the first this many, in the read's order.
    PastFirst(usize),
    /// Past the first this many of each of several reads merged into one.
    PastFirstOfEach(usize),
    /// Each over this many instructions or blocks.
    TooLarge {
        /// Most instructions one may hold.
        instructions: usize,
        /// Most basic blocks one may hold.
        blocks: usize,
    },
    /// The decompiler gave no text for it.
    NotDecompiled,
    /// Past this many instructions or blocks summed over those read.
    PastTotal {
        /// Most instructions the read ones hold together.
        instructions: usize,
        /// Most basic blocks the read ones hold together.
        blocks: usize,
    },
    /// Once this many emulator runs were spent.
    RunsSpent(usize),
    /// In a function that was not read.
    InCallersNotRead,
    /// Listed by the cross-references but missing from the decompiled text.
    NotInText,
}

impl fmt::Display for Cause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Cause::PastFirst(n) => write!(f, "past the first {n}"),
            Cause::PastFirstOfEach(n) => write!(f, "past the first {n} of each"),
            Cause::TooLarge {
                instructions,
                blocks,
            } => write!(f, "over {instructions} instructions or {blocks} blocks"),
            Cause::NotDecompiled => f.write_str("not decompiled"),
            Cause::PastTotal {
                instructions,
                blocks,
            } => write!(
                f,
                "past {instructions} instructions or {blocks} blocks in all"
            ),
            Cause::RunsSpent(n) => write!(f, "once {n} runs were spent"),
            Cause::InCallersNotRead => f.write_str("in callers not read"),
            Cause::NotInText => f.write_str("not in the decompiled text"),
        }
    }
}

/// How much of a capped read of one kind of thing was done: how many it was
/// offered, and how many each cause left; the rest were read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Coverage<N> {
    /// How many the read was offered.
    total: usize,
    /// How many each cause left, in the order the causes were first cut,
    /// none zero.
    cuts: Vec<(Cause, usize)>,
    /// What is counted.
    noun: PhantomData<N>,
}

impl<N> Default for Coverage<N> {
    fn default() -> Self {
        Coverage::new(0)
    }
}

impl<N> Coverage<N> {
    /// Returns the coverage of a read offered `total`, nothing left yet.
    ///
    /// # Arguments
    ///
    /// * `total` - How many the read is offered.
    #[must_use]
    pub(super) fn new(total: usize) -> Self {
        Coverage {
            total,
            cuts: Vec::new(),
            noun: PhantomData,
        }
    }

    /// Counts `count` more left under `cause`.
    ///
    /// # Arguments
    ///
    /// * `cause` - Why they were left.
    /// * `count` - How many; zero changes nothing.
    pub(super) fn cut(&mut self, cause: Cause, count: usize) {
        if count == 0 {
            return;
        }
        match self.cuts.iter_mut().find(|(c, _)| *c == cause) {
            Some((_, n)) => *n = n.saturating_add(count),
            None => self.cuts.push((cause, count)),
        }
    }

    /// Adds another read of the same kind: its offer and what it left.
    ///
    /// # Arguments
    ///
    /// * `other` - The other read.
    pub(super) fn merge(&mut self, other: &Coverage<N>) {
        self.total = self.total.saturating_add(other.total);
        for &(cause, count) in &other.cuts {
            self.cut(cause, count);
        }
    }

    /// Returns the coverage with each count cap stated per read, for a read
    /// merged with others of its kind that each had a cap of their own.
    #[must_use]
    pub(super) fn of_each(mut self) -> Self {
        for (cause, _) in &mut self.cuts {
            *cause = match *cause {
                Cause::PastFirst(n) => Cause::PastFirstOfEach(n),
                same @ (Cause::PastFirstOfEach(_)
                | Cause::TooLarge { .. }
                | Cause::NotDecompiled
                | Cause::PastTotal { .. }
                | Cause::RunsSpent(_)
                | Cause::InCallersNotRead
                | Cause::NotInText) => same,
            };
        }
        self
    }

    /// Returns how many were read: those no cause left.
    #[must_use]
    pub(super) fn read(&self) -> usize {
        let left = self
            .cuts
            .iter()
            .fold(0usize, |sum, (_, n)| sum.saturating_add(*n));
        self.total.saturating_sub(left)
    }

    /// Tells whether only a count cap left some, so what was read is the
    /// first ones in the read's order. Past a total a smaller later one may
    /// still be read.
    #[must_use]
    pub(super) fn capped(&self) -> bool {
        let first_ones = |cause: &Cause| match cause {
            Cause::PastFirst(_) | Cause::PastFirstOfEach(_) | Cause::RunsSpent(_) => Some(true),
            Cause::PastTotal { .. } => Some(false),
            Cause::TooLarge { .. }
            | Cause::NotDecompiled
            | Cause::InCallersNotRead
            | Cause::NotInText => None,
        };
        let mut caps = self.cuts.iter().filter_map(|(cause, _)| first_ones(cause));
        caps.next()
            .is_some_and(|first| first && caps.all(|next| next))
    }
}

impl<N: Noun> Coverage<N> {
    /// Returns what the read left unread as one phrase,
    /// `256 of 257 callers read (1 caller past the first 256)`.
    ///
    /// # Returns
    ///
    /// The phrase, or `None` when every one offered was read.
    #[must_use]
    pub(super) fn note(&self) -> Option<String> {
        if self.cuts.is_empty() {
            return None;
        }
        let causes: Vec<String> = self
            .cuts
            .iter()
            .map(|(cause, n)| format!("{n} {}{} {cause}", N::ONE, plural(*n)))
            .collect();
        Some(format!(
            "{} of {} {}{} read ({})",
            self.read(),
            self.total,
            N::ONE,
            plural(self.total),
            causes.join(", ")
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{Caller, Cause, Coverage};

    /// The causes are written in the order first cut, a repeated cause
    /// summed, a zero one left out, a merged read added, and the read
    /// derived from the rest; a read that left none has no note.
    ///
    /// # Panics
    ///
    /// When the phrase or the read count differ.
    #[test]
    fn the_coverage_names_each_cause_that_left_some() {
        let mut coverage: Coverage<Caller> = Coverage::new(10);
        coverage.cut(Cause::PastFirst(256), 1);
        coverage.cut(
            Cause::TooLarge {
                instructions: 32_768,
                blocks: 4096,
            },
            0,
        );
        coverage.cut(Cause::PastFirst(256), 2);
        let mut other: Coverage<Caller> = Coverage::new(2);
        other.cut(Cause::NotDecompiled, 1);
        coverage.merge(&other);
        assert_eq!(coverage.read(), 8);
        assert_eq!(
            coverage.note().as_deref(),
            Some("8 of 12 callers read (3 callers past the first 256, 1 caller not decompiled)")
        );
        assert!(coverage.capped());
        coverage.cut(
            Cause::PastTotal {
                instructions: 9,
                blocks: 9,
            },
            1,
        );
        assert!(!coverage.capped());
        assert_eq!(Coverage::<Caller>::new(1).note(), None);
    }
}
