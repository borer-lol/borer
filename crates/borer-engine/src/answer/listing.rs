//! An answer read once into the lines a front end draws as a table.

use std::ops::Range;

use crate::analysis::{hex_prefixed, parse_addr};
use crate::table::{self, Line};

/// Where an answer's rows hold an address, as its resource states it, so
/// a front end links that cell and no other.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Place {
    /// Every cell of the named column.
    Column(&'static str),
    /// The space-separated word at this index, from 0, of a row of an
    /// answer with no columns.
    Word(usize),
}

/// An answer's text with its lines read once: notes, at most one column
/// header and rows, each row's fields, and the total the engine's pager
/// counted when it paged the answer.
///
/// This is a bridge. Answers are written as text for agents, and a
/// listing reads that text back with the reader paging uses
/// ([`table::classify`]), so a front end draws the rows without a reader of
/// its own; which cells are addresses is not read off the text but stated
/// by the answer's resource ([`Place`]), and a test holds every stated
/// cell to an address the program maps. When a producer builds its rows
/// typed, it builds its listing from them and its statement of places is
/// deleted; once no statement is left, this read mode is deleted with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listing {
    /// The answer as an agent reads it.
    text: String,
    /// Each line's kind and where it lies in [`Listing::text`], in order.
    lines: Vec<(Line, Range<usize>)>,
    /// The index in [`Listing::lines`] of each row, in order.
    rows: Vec<usize>,
    /// The column names, `None` for an answer whose rows are whole lines.
    columns: Option<Vec<String>>,
    /// The rows of the whole answer, as the engine's pager counted them;
    /// `None` when it did not page the answer.
    total: Option<usize>,
    /// Where the rows hold addresses, as the resource states it.
    places: &'static [Place],
}

impl Listing {
    /// Reads an answer's lines once.
    ///
    /// # Arguments
    ///
    /// * `text` - The answer.
    /// * `total` - The rows the engine's pager counted, `None` when it did
    ///   not page the answer.
    /// * `places` - Where the rows hold addresses.
    pub(crate) fn read(text: String, total: Option<usize>, places: &'static [Place]) -> Listing {
        let columns = table::columns(&text);
        let mut lines = Vec::new();
        let mut rows = Vec::new();
        for (kind, line) in table::classified(&text) {
            if kind == Line::Row {
                rows.push(lines.len());
            }
            let range = text.substr_range(line).map_or_default(Range::from);
            lines.push((kind, range));
        }
        Listing {
            text,
            lines,
            rows,
            columns,
            total,
            places,
        }
    }

    /// Returns the answer as an agent reads it, byte for byte.
    #[must_use]
    pub fn spell(&self) -> &str {
        &self.text
    }

    /// Returns the column names, `None` for an answer whose rows are whole
    /// lines (one written in padded columns, or in prose).
    #[must_use]
    pub fn columns(&self) -> Option<&[String]> {
        self.columns.as_deref()
    }

    /// Returns how many rows the whole answer holds, as the engine's pager
    /// counted them when it cut this page.
    ///
    /// # Returns
    ///
    /// The count, `None` when the engine did not page the answer: it was
    /// read whole, or it pages itself and says its count in a note.
    #[must_use]
    pub fn total(&self) -> Option<usize> {
        self.total
    }

    /// Returns each line with what it is, in order.
    pub fn lines(&self) -> impl Iterator<Item = (Line, &str)> {
        self.lines
            .iter()
            .map(|(kind, range)| (*kind, self.text.get(range.clone()).unwrap_or_default()))
    }

    /// Returns how many rows this answer shows.
    #[must_use]
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Returns whether this answer shows no row.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Returns one row's fields: its tab-separated cells, one per column,
    /// the last keeping any tab past them; the whole line for an answer
    /// with no columns.
    ///
    /// # Arguments
    ///
    /// * `row` - The row, from 0.
    ///
    /// # Returns
    ///
    /// The fields, `None` past the last row.
    #[must_use]
    pub fn fields(&self, row: usize) -> Option<Vec<&str>> {
        Some(self.cells(row)?.collect())
    }

    /// Splits one row, leaving tabs beyond the columns in the final cell.
    ///
    /// # Arguments
    ///
    /// * `row` - The row, from 0.
    ///
    /// # Returns
    ///
    /// The cells, or `None` past the last row.
    fn cells(&self, row: usize) -> Option<impl Iterator<Item = &str>> {
        let count = self.columns.as_ref().map_or(1, Vec::len);
        Some(self.row(row)?.splitn(count, '\t'))
    }

    /// Returns where this answer's rows hold addresses, as its resource
    /// states it: none for an answer with no address cell.
    #[must_use]
    pub fn places(&self) -> &'static [Place] {
        self.places
    }

    /// Returns the cell a place names in one row: the column's field, or
    /// the word of a row with no columns.
    ///
    /// # Arguments
    ///
    /// * `row` - The row, from 0.
    /// * `at` - The place.
    ///
    /// # Returns
    ///
    /// The cell, `None` past the last row, for a column the answer does not
    /// name, or for a word the row does not have.
    #[must_use]
    pub fn cell(&self, row: usize, at: Place) -> Option<&str> {
        match at {
            Place::Column(name) => {
                let column = self.columns()?.iter().position(|c| c == name)?;
                self.cells(row)?.nth(column)
            }
            Place::Word(n) => self
                .columns
                .is_none()
                .then(|| self.row(row)?.split_whitespace().nth(n))
                .flatten(),
        }
    }

    /// Returns the address a stated place holds in one row, read with the
    /// engine's reader of `0x` addresses ([`parse_addr`]).
    ///
    /// # Arguments
    ///
    /// * `row` - The row, from 0.
    /// * `at` - The place.
    ///
    /// # Returns
    ///
    /// The address, `None` when the answer's resource does not state the
    /// place, or the cell is no `0x` address (an empty mark such as `-`).
    #[must_use]
    pub fn place(&self, row: usize, at: Place) -> Option<u64> {
        if !self.places.contains(&at) {
            return None;
        }
        self.cell(row, at)
            .filter(|cell| hex_prefixed(cell))
            .and_then(parse_addr)
    }

    /// Returns one row's line.
    ///
    /// # Arguments
    ///
    /// * `row` - The row, from 0.
    fn row(&self, row: usize) -> Option<&str> {
        let (_, range) = self.lines.get(*self.rows.get(row)?)?;
        self.text.get(range.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::Listing;

    /// Reads individual cells without losing row boundaries or extra tabs.
    ///
    /// # Panics
    ///
    /// When a cell differs from the corresponding field or word.
    #[test]
    fn cells_keep_tabs_in_the_last_column_and_skip_blank_lines() {
        use super::Place;

        let text = "# rows\r\n\r\na\tb\r\n1\tπ\t3\r\n\n1";
        let tabbed = Listing::read(text.to_owned(), None, &[]);
        assert_eq!(tabbed.cell(0, Place::Column("b")), Some("π\t3"));
        assert_eq!(tabbed.cell(1, Place::Column("b")), None);
        assert_eq!(tabbed.cell(0, Place::Word(0)), None);
        assert_eq!(tabbed.cell(2, Place::Column("a")), None);
        let plain = Listing::read("  x  y\tz\n".to_owned(), None, &[]);
        assert_eq!(plain.cell(0, Place::Word(2)), Some("z"));
        assert_eq!(plain.cell(0, Place::Column("a")), None);
    }

    /// A listing spells its text as it was given, padded columns, a
    /// carriage return and a missing last newline included, and reads a
    /// padded row as one field.
    ///
    /// # Panics
    ///
    /// When the spelling or a field differs.
    #[test]
    fn a_listing_keeps_its_text_verbatim() {
        let text = "# site       caller\r\n0x10         main\n\n0x20         f";
        let read = Listing::read(text.to_owned(), None, &[]);
        assert_eq!(read.spell(), text);
        assert_eq!(read.fields(1), Some(vec!["0x20         f"]));
        let tabbed = Listing::read("va\tname\n0x10\tmain\tmore\n".to_owned(), Some(4), &[]);
        assert_eq!(tabbed.fields(0), Some(vec!["0x10", "main\tmore"]));
        assert_eq!(tabbed.total(), Some(4));
    }
}
