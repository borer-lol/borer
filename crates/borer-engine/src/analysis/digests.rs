//! The digest of each map of an [`Overlay`](super::Overlay), which
//! [`Overlay::fingerprint`](super::Overlay::fingerprint) folds together.

use std::collections::BTreeMap;

use super::reads::{FNV_BASIS, fnv1a};
use super::{decompile, protos, stated, utypes};
use crate::num::from_usize;

/// Digests a map with what `entry` folds of each of its entries, in key
/// order.
///
/// # Arguments
///
/// * `map` - The map.
/// * `entry` - Folds one entry into the hash.
fn digested<K, V>(map: &BTreeMap<K, V>, entry: impl Fn(&mut u64, &K, &V)) -> u64 {
    let mut h = FNV_BASIS;
    for (key, value) in map {
        entry(&mut h, key, value);
    }
    h
}

/// Digests [`super::Overlay::names`] or [`super::Overlay::comments`]: each
/// address, and its text behind the text's length.
///
/// # Arguments
///
/// * `texts` - The map.
pub(super) fn texts(texts: &BTreeMap<u64, String>) -> u64 {
    digested(texts, |h, addr, text| {
        fnv1a(h, &addr.to_le_bytes());
        fnv1a(h, &from_usize(text.len()).to_le_bytes());
        fnv1a(h, text.as_bytes());
    })
}

/// Digests [`super::Overlay::types`].
///
/// # Arguments
///
/// * `types` - The map.
pub(super) fn types(types: &BTreeMap<String, utypes::UserType>) -> u64 {
    digested(types, |h, name, ty| {
        fnv1a(h, &from_usize(name.len()).to_le_bytes());
        fnv1a(h, name.as_bytes());
        ty.fold(&mut |bytes: &[u8]| fnv1a(h, bytes));
        fnv1a(h, &[0]);
    })
}

/// Digests [`super::Overlay::applied`].
///
/// # Arguments
///
/// * `applied` - The map.
pub(super) fn applied(applied: &BTreeMap<u64, utypes::TypeExpr>) -> u64 {
    digested(applied, |h, addr, ty| {
        fnv1a(h, &addr.to_le_bytes());
        let text = ty.spell();
        fnv1a(h, &from_usize(text.len()).to_le_bytes());
        fnv1a(h, text.as_bytes());
    })
}

/// Digests [`super::Overlay::prototypes`].
///
/// # Arguments
///
/// * `prototypes` - The map.
pub(super) fn prototypes(prototypes: &BTreeMap<u64, protos::Proto>) -> u64 {
    digested(prototypes, |h, addr, proto| {
        fnv1a(h, &addr.to_le_bytes());
        fnv1a(h, proto.spell().as_bytes());
        fnv1a(h, &[0]);
    })
}

/// Digests [`super::Overlay::vars`].
///
/// # Arguments
///
/// * `functions` - The map.
pub(super) fn vars(functions: &BTreeMap<u64, BTreeMap<protos::VarKey, protos::Var>>) -> u64 {
    digested(functions, |h, addr, vars| {
        for (key, var) in vars {
            fnv1a(h, &addr.to_le_bytes());
            match key {
                protos::VarKey::Param(i) => fnv1a(h, &[0, *i]),
                protos::VarKey::Slot(off) => {
                    fnv1a(h, &[1]);
                    fnv1a(h, &off.to_le_bytes());
                }
            }
            fnv1a(h, var.spell().as_bytes());
            fnv1a(h, &[0]);
        }
    })
}

/// Digests [`super::Overlay::fields`].
///
/// # Arguments
///
/// * `classes` - The map.
pub(super) fn fields(classes: &BTreeMap<String, BTreeMap<u64, stated::Field>>) -> u64 {
    digested(classes, |h, class, fields| {
        for (off, field) in fields {
            fnv1a(h, class.as_bytes());
            fnv1a(h, &[0]);
            fnv1a(h, &off.to_le_bytes());
            fnv1a(h, field.spell().as_bytes());
            fnv1a(h, &[0]);
        }
    })
}

/// Digests [`super::Overlay::enums`], each table under the function it is keyed
/// by.
///
/// # Arguments
///
/// * `tables` - The map.
pub(super) fn tables(tables: &BTreeMap<String, decompile::EnumTable>) -> u64 {
    digested(tables, |h, function, table| {
        fnv1a(h, function.as_bytes());
        fnv1a(h, &[0]);
        fnv1a(h, table.name.as_bytes());
        fnv1a(h, &[0]);
        fnv1a(h, &table.param.map_or(0, |p| p + 1).to_le_bytes());
        for (value, member) in &table.members {
            fnv1a(h, &value.to_le_bytes());
            fnv1a(h, member.as_bytes());
            fnv1a(h, &[0]);
        }
    })
}

#[cfg(test)]
mod tests {
    use super::super::decompile::verify::Rng;
    use super::super::{EnumSource, Overlay};
    use super::*;

    /// Returns an overlay of the same entries whose maps keep no digest.
    ///
    /// # Arguments
    ///
    /// * `o` - The overlay.
    fn undigested(o: &Overlay) -> Overlay {
        Overlay {
            names: o.names.raw().clone().into(),
            comments: o.comments.raw().clone().into(),
            types: o.types.raw().clone().into(),
            fields: o.fields.raw().clone().into(),
            enum_source: o.enum_source,
            ..Overlay::default()
        }
    }

    /// Makes one drawn change to an overlay through one of the ways a map is
    /// written.
    ///
    /// # Arguments
    ///
    /// * `o` - The overlay.
    /// * `draw` - Draws the change.
    fn change(o: &mut Overlay, draw: &mut Rng) {
        let at = from_usize(draw.below(8));
        let text = format!("t{}", draw.below(4));
        let class = || format!("C{at}");
        let field = stated::Field {
            name: text.clone(),
            ty: None,
        };
        match draw.below(9) {
            0 => _ = o.names.insert(at, text),
            1 => _ = o.names.remove(&at),
            2 => _ = o.comments.insert(at, text),
            3 => o.comments.retain(|&k, _| k != at),
            4 => {
                let alias = utypes::UserType::Alias(utypes::TypeExpr::Named(text));
                o.types.insert(class(), alias);
            }
            5 => _ = o.fields.entry(class()).or_default().insert(8, field),
            6 => o.names.values_mut().for_each(|name| name.push('_')),
            7 => o.names = std::iter::once((at, text)).collect(),
            _ => o.enum_source = EnumSource::Binary,
        }
    }

    /// A fingerprint of kept digests is the one of the entries read afresh,
    /// after every kind of write and through copies.
    ///
    /// # Panics
    ///
    /// When a write leaves a digest standing, or a copy takes a stale one.
    #[test]
    fn a_kept_digest_never_outlives_a_write() {
        let mut draw = Rng(0x9e37_79b9_7f4a_7c15);
        let mut o = Overlay::default();
        for step in 0..2_000 {
            let before = o.clone();
            let was = before.fingerprint();
            change(&mut o, &mut draw);
            assert_eq!(o.fingerprint(), undigested(&o).fingerprint(), "{step}");
            assert_eq!(before.fingerprint(), was, "{step}");
            assert_eq!(o.edits_key(), o.without_tables().fingerprint(), "{step}");
            let tried = Overlay {
                passes: decompile::Passes::after(1),
                ..o.clone()
            };
            assert_eq!(tried.names_key(), o.fingerprint(), "{step}");
            assert_ne!(tried.fingerprint(), o.fingerprint(), "{step}");
            let same = o.names == before.names
                && o.comments == before.comments
                && o.types == before.types
                && o.fields == before.fields
                && o.enum_source == before.enum_source;
            assert_eq!(o.fingerprint() == was, same, "{step}");
        }
    }

    /// One text at one address is a name in one overlay and a comment in
    /// another, and a digest worked out changes neither how a map compares
    /// nor how it prints.
    ///
    /// # Panics
    ///
    /// When the two overlays share a fingerprint, or a digest shows.
    #[test]
    fn a_digest_tells_maps_apart_and_does_not_show() {
        let (mut named, mut said) = (Overlay::default(), Overlay::default());
        named.names.insert(0x1000, "start".to_owned());
        said.comments.insert(0x1000, "start".to_owned());
        assert_ne!(named.fingerprint(), said.fingerprint());
        let fresh = undigested(&named);
        assert_eq!(named.names, fresh.names);
        assert_eq!(format!("{named:?}"), format!("{fresh:?}"));
    }
}
