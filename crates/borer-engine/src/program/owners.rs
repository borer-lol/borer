//! Which section maps a file offset, by binary search.

use std::collections::BTreeSet;

use super::Program;

/// The file extents of a program's sections, cut wherever one begins or
/// ends, each run under the first-declared section covering it: what
/// [`Program::offset_mapping`] answers, found by binary search.
#[derive(Debug)]
pub(crate) struct Owners(Vec<(u64, u64, usize)>);

impl Owners {
    /// Returns the runs of `p`'s sections, `(start, end, section)` in file
    /// order, end exclusive, from one sweep over their edges.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded program.
    pub(crate) fn of(p: &Program) -> Self {
        let mut edges: Vec<(u64, bool, usize)> = p
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| s.file_off.0.saturating_add(s.file_size) > s.file_off.0)
            .flat_map(|(i, s)| {
                let end = s.file_off.0.saturating_add(s.file_size);
                [(s.file_off.0, true, i), (end, false, i)]
            })
            .collect();
        edges.sort_unstable();
        let mut open = BTreeSet::new();
        let mut runs = Vec::new();
        let mut at = 0;
        for (pos, opens, i) in edges {
            if let Some(&first) = open.first()
                && pos > at
            {
                runs.push((at, pos, first));
            }
            at = pos;
            if opens {
                open.insert(i);
            } else {
                open.remove(&i);
            }
        }
        Self(runs)
    }

    /// Returns what [`Program::offset_mapping`] answers for `off`.
    ///
    /// # Arguments
    ///
    /// * `p` - The program the runs were made of.
    /// * `off` - A file offset.
    pub(crate) fn at(&self, p: &Program, off: u64) -> Option<(usize, u64)> {
        let k = self.0.partition_point(|&(_, end, _)| end <= off);
        let &(start, _, i) = self.0.get(k)?;
        if start > off {
            return None;
        }
        let s = p.sections.get(i)?;
        match s.va.0.checked_add(off - s.file_off.0) {
            Some(va) => Some((i, va)),
            None => p.offset_mapping(off),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Arch, Section};

    /// The section runs answer what the program's linear scan answers for
    /// every offset, where sections overlap, nest, sit empty or map past
    /// the top of the address space.
    ///
    /// # Panics
    ///
    /// When a run names another section or address than the scan.
    #[test]
    fn section_runs_answer_what_the_scan_answers() {
        let far = Section::mapped("far", u64::MAX - 0x10, 0x200, 0x80, false, false);
        let sections = vec![
            Section::mapped("b", 0x9000, 0x80, 0x180, false, false),
            Section::mapped("a", 0x1000, 0, 0x100, false, false),
            Section::mapped("c", 0x5000, 0x40, 0x20, false, false),
            Section::mapped("empty", 0x7000, 0x60, 0, false, false),
            far,
            Section::mapped("d", 0xa000, 0x1c0, 0x80, false, false),
        ];
        let p = Program::raw(vec![0; 0x300], Arch::X86_64, 0, None, sections);
        let owners = Owners::of(&p);
        for off in 0..0x300 {
            assert_eq!(owners.at(&p, off), p.offset_mapping(off), "{off:#x}");
        }
    }
}
