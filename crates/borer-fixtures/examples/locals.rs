//! Ground-truth locals for the PDB locals test.
//!
//! Built unoptimized like every fixture, so each local keeps a stack slot
//! and the compiler's debug records place it at a frame-relative address,
//! which an optimized build describes as a register or drops.

#![expect(clippy::print_stdout, reason = "it reports on stdout")]

/// An opaque call, never inlined, that a local must outlive.
///
/// # Arguments
///
/// * `x` - The value to double.
///
/// # Returns
///
/// `x` doubled, wrapping.
#[inline(never)]
fn sides(x: u32) -> u32 {
    x.wrapping_add(x)
}

/// Holds the locals the test expects the PDB to name: `alpha`, `beta` and
/// `gamma`, each read through a black-boxed pointer across a call.
///
/// # Arguments
///
/// * `x` - The seed the locals derive from.
///
/// # Returns
///
/// The sum of the locals and the call's result, wrapping.
#[inline(never)]
fn locals_probe(x: u32) -> u64 {
    let alpha = u64::from(x).wrapping_mul(3);
    let beta = x.wrapping_add(7);
    let [low, ..] = x.to_le_bytes();
    let gamma = u16::from(low);
    let (a, b, g) = std::hint::black_box((&alpha, &beta, &gamma));
    let keep = sides(std::hint::black_box(x));
    a.wrapping_add(u64::from(*b))
        .wrapping_add(u64::from(*g))
        .wrapping_add(u64::from(keep))
}

/// Runs the probe and prints what it read.
fn main() {
    println!(
        "locals_probe(5) = {}",
        locals_probe(std::hint::black_box(5))
    );
}
