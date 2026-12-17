//! Delay import diagnostics.

use super::tables::{damaged, exports_then_delay};
use super::{load, put32, serial};

/// A delay descriptor with an unmapped name table reports its module.
///
/// # Panics
///
/// When the mapped entry is lost or the damaged table goes unreported.
#[test]
fn delay_name_table_damage_names_its_module() {
    let _serial = serial();
    let mut bytes = exports_then_delay(0, 1);
    let valid = load(bytes.clone());
    let first = "the delay-load table: the name table of D.dll maps nowhere";
    assert_eq!(valid.headers.delay_imports.len(), 1);
    assert!(!damaged(&valid, first, 1));
    let name_table = bytes.len() - 0x1000 + 0x50;
    put32(&mut bytes, name_table, 0x7000_0000);
    let broken = load(bytes);
    assert!(broken.headers.delay_imports.is_empty());
    assert!(damaged(&broken, first, 1), "{:?}", broken.headers.lenient);
}
