//! What a capped read left unread, each count under the cause that left it,
//! written one way by every reader that caps its work.

use crate::text::plural;

/// One cause a capped read stopped at, and how much it left.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Cut {
    /// How many it left.
    count: usize,
    /// What it counts, singular (`caller`, `call site`).
    noun: &'static str,
    /// The cause, written after the counted noun (`past the first 256`).
    cause: String,
}

/// What a capped read left unread, by cause, in the order the causes were
/// first added.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Cuts(Vec<Cut>);

impl Cuts {
    /// Adds what one cause left, to the count already under the same noun
    /// and cause.
    ///
    /// # Arguments
    ///
    /// * `count` - How many it left; zero is kept off the note.
    /// * `noun` - What it counts, singular.
    /// * `cause` - The cause, written after the counted noun.
    pub(super) fn add(&mut self, count: usize, noun: &'static str, cause: String) {
        match self
            .0
            .iter_mut()
            .find(|c| c.noun == noun && c.cause == cause)
        {
            Some(cut) => cut.count = cut.count.saturating_add(count),
            None => self.0.push(Cut { count, noun, cause }),
        }
    }

    /// Returns how many the causes left in all.
    #[must_use]
    pub(super) fn count(&self) -> usize {
        self.0.iter().fold(0, |sum, c| sum.saturating_add(c.count))
    }

    /// Returns the causes that left any as one phrase,
    /// `3 callers over 32768 instructions, 1 caller not decompiled`.
    ///
    /// # Returns
    ///
    /// The phrase, empty when no cause left anything.
    #[must_use]
    pub(super) fn note(&self) -> String {
        self.0
            .iter()
            .filter(|c| c.count > 0)
            .map(|c| format!("{} {}{} {}", c.count, c.noun, plural(c.count), c.cause))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// How much of a capped read was done: how many it was offered, and what
/// each cause left of them; the rest were read.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Coverage {
    /// How many the read was offered.
    pub(super) total: usize,
    /// What each cause left of them.
    pub(super) cuts: Cuts,
}

impl Coverage {
    /// Returns how many were read: those no cause left.
    #[must_use]
    pub(super) fn read(&self) -> usize {
        self.total.saturating_sub(self.cuts.count())
    }

    /// Returns the read's coverage as one phrase,
    /// `256 of 257 callers read (1 caller past the first 256)`.
    ///
    /// # Arguments
    ///
    /// * `noun` - What was offered, singular.
    ///
    /// # Returns
    ///
    /// The phrase, the causes in parentheses when any left something.
    #[must_use]
    pub(super) fn summary(&self, noun: &str) -> String {
        let note = self.cuts.note();
        format!(
            "{} of {} {noun}{} read{}",
            self.read(),
            self.total,
            plural(self.total),
            if note.is_empty() {
                String::new()
            } else {
                format!(" ({note})")
            }
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{Coverage, Cuts};

    /// The causes are written in the order first added, a repeated cause
    /// summed, a zero one left out, and the read derived from the rest.
    ///
    /// # Panics
    ///
    /// When the phrase or the read count differ.
    #[test]
    fn the_coverage_names_each_cause_that_left_some() {
        let mut cuts = Cuts::default();
        cuts.add(1, "caller", "past the first 256".to_owned());
        cuts.add(0, "caller", "over 32768 instructions".to_owned());
        cuts.add(2, "caller", "past the first 256".to_owned());
        cuts.add(1, "caller", "not decompiled".to_owned());
        let coverage = Coverage { total: 10, cuts };
        assert_eq!(coverage.read(), 6);
        assert_eq!(
            coverage.summary("caller"),
            "6 of 10 callers read (3 callers past the first 256, 1 caller not decompiled)"
        );
        assert_eq!(
            Coverage {
                total: 1,
                cuts: Cuts::default()
            }
            .summary("caller"),
            "1 of 1 caller read"
        );
    }
}
