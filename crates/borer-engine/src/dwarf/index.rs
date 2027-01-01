//! What the index forms of DWARF 5 read: a unit's own part of
//! `.debug_str_offsets` and of `.debug_addr`, found from the bases its root
//! entry states.

use super::{Attribute, Cursor, Sizes, Table, Text, Value, initial_length, value};
use crate::num::from_usize;

/// `DW_AT_str_offsets_base`: where the unit's string offsets begin.
const AT_STR_OFFSETS_BASE: u64 = 0x72;
/// `DW_AT_addr_base`: where the unit's addresses begin.
const AT_ADDR_BASE: u64 = 0x73;
/// `DW_OP_addr`: places a variable at the fixed address that follows it.
const OP_ADDR: u8 = 0x03;
/// `DW_OP_addrx`: [`OP_ADDR`] with the address stated as a `ULEB128` index
/// into the unit's addresses.
const OP_ADDRX: u8 = 0xa1;

/// The sections the index forms of DWARF 5 read through.
#[derive(Clone, Copy, Default)]
pub(super) struct IndexSections<'a> {
    /// `.debug_str_offsets`, for `DW_FORM_strx` and its fixed widths.
    pub(super) str_offsets: &'a [u8],
    /// `.debug_addr`, for `DW_FORM_addrx`, its fixed widths and
    /// `DW_OP_addrx`.
    pub(super) addresses: &'a [u8],
}

/// One unit's entries of [`IndexSections`], each empty when the unit states no
/// base for it.
#[derive(Clone, Copy, Default)]
pub(super) struct UnitTables<'a> {
    /// Offsets into `.debug_str`, each as wide as [`Sizes::offset`].
    pub(super) str_offsets: &'a [u8],
    /// Addresses, each as wide as [`Sizes::address`].
    pub(super) addresses: &'a [u8],
}

/// Reads an entry of a unit's table.
///
/// # Arguments
///
/// * `table` - The unit's entries.
/// * `index` - The entry's index.
/// * `width` - Bytes in one entry.
///
/// # Returns
///
/// The entry, or `None` when the table does not hold all of it or no entry is
/// that wide.
pub(super) fn indexed(table: &[u8], index: u64, width: usize) -> Option<u64> {
    if !matches!(width, 1..=8) {
        return None;
    }
    let at = usize::try_from(index).ok()?.checked_mul(width)?;
    Cursor::new(table, at).uint(width)
}

/// Returns a unit's entries in `.debug_str_offsets` or `.debug_addr`.
///
/// A base points past the header of the unit's entries (DWARF 5, 7.26 and
/// 7.27), which is as long for both sections. The header must be there and
/// agree with the unit, so a base a linker has not filled in finds nothing.
///
/// # Arguments
///
/// * `section` - The whole section.
/// * `base` - The section offset the unit states.
/// * `sizes` - How wide the unit's sized forms are.
/// * `last` - The header's last two bytes: zero for string offsets, the
///   address size and a segment selector size of zero for addresses.
///
/// # Returns
///
/// The entries the section holds, or `None` when no such header is there.
fn unit_entries(section: &[u8], base: u64, sizes: Sizes, last: u64) -> Option<&[u8]> {
    let first = usize::try_from(base).ok()?;
    let mut c = Cursor::new(section, first.checked_sub(2 * sizes.offset)?);
    let (offset, end) = initial_length(&mut c)?;
    if offset != sizes.offset || c.uint(2)? != 5 || c.uint(2)? != last {
        return None;
    }
    section.get(first..end.min(section.len()))
}

/// Returns the tables a unit's index forms read, from the bases its root entry
/// states.
///
/// The root is read ahead of the walk because a base may follow an attribute
/// that needs it. A unit without a base has no table: the standard counts an
/// index from the base alone (DWARF 5, 3.1.1, items 13 and 14) and gives no
/// default for one.
///
/// # Arguments
///
/// * `sections` - The sections the tables are in.
/// * `c` - A cursor at the root entry, over no more than the unit.
/// * `abbrevs` - The unit's abbreviations.
/// * `sizes` - How wide the unit's sized forms are.
/// * `text` - The walk's budgets, charged for the root's abbreviation.
pub(super) fn unit_tables<'a>(
    sections: IndexSections<'a>,
    mut c: Cursor<'_>,
    abbrevs: &Table<'_>,
    sizes: Sizes,
    text: &mut Text,
) -> UnitTables<'a> {
    let mut tables = UnitTables::default();
    if sections.str_offsets.is_empty() && sections.addresses.is_empty() {
        return tables;
    }
    let root = c.uleb().and_then(|code| abbrevs.get(&code));
    let root = root.map_or(&[][..], |r| r.attributes);
    if !text.works(root.len()) {
        return tables;
    }
    let mut shape = Cursor::new(root, 0);
    while let Some(a) = Attribute::read(&mut shape) {
        let none = UnitTables::default();
        let Some(v) = value(&mut c, a.form, a.implicit, sizes, none) else {
            break;
        };
        match (a.at, v) {
            (AT_STR_OFFSETS_BASE, Value::Int(base)) => {
                tables.str_offsets =
                    unit_entries(sections.str_offsets, base, sizes, 0).unwrap_or_default();
            }
            (AT_ADDR_BASE, Value::Int(base)) => {
                let last = from_usize(sizes.address);
                tables.addresses =
                    unit_entries(sections.addresses, base, sizes, last).unwrap_or_default();
            }
            _ => {}
        }
    }
    tables
}

/// Returns the fixed address a variable's location states.
///
/// # Arguments
///
/// * `expr` - The expression's bytes.
/// * `word` - The unit's address size in bytes.
/// * `addresses` - The unit's addresses ([`UnitTables::addresses`]).
///
/// # Returns
///
/// The address, or `None` when the expression is not one address alone or its
/// index does not resolve.
pub(super) fn fixed_address(expr: &[u8], word: usize, addresses: &[u8]) -> Option<u64> {
    let mut c = Cursor::new(expr, 0);
    let addr = match c.u8()? {
        OP_ADDR => c.uint(word)?,
        OP_ADDRX => indexed(addresses, c.uleb()?, word)?,
        _ => return None,
    };
    c.done(expr.len()).then_some(addr)
}

/// Reads the index a string or address index form states.
///
/// # Arguments
///
/// * `c` - The cursor, at the value.
/// * `form` - `DW_FORM_strx`, `DW_FORM_addrx`, or one of their fixed widths,
///   which are numbered in order of their one to four bytes.
///
/// # Returns
///
/// The index, or `None` when the bytes run out.
pub(super) fn form_index(c: &mut Cursor<'_>, form: u64) -> Option<u64> {
    match form {
        0x25 | 0x29 => c.uint(1),
        0x26 | 0x2a => c.uint(2),
        0x27 | 0x2b => c.uint(3),
        0x28 | 0x2c => c.uint(4),
        _ => c.uleb(),
    }
}
