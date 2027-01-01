//! DWARF read from bytes a compiler wrote, not from bytes built with the
//! reader's own constants.
//!
//! The sections are a compiler's own ([`crate::dwarf_unit`],
//! [`crate::dwarf5_unit`]).

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::dwarf_unit::{ABBREV, INFO, STR, TEXT};
use crate::dwarf5_unit;
use crate::elfgen::{self, AX, EM_X86_64, ET_EXEC, PROGBITS, Sec, WA};
use borer_engine::program::Program;

/// Builds an image holding `scale` and the given debug sections.
///
/// # Arguments
///
/// * `info` - `.debug_info`.
/// * `abbrev` - `.debug_abbrev`.
///
/// # Returns
///
/// The image's bytes.
fn scale(info: &[u8], abbrev: &[u8]) -> Vec<u8> {
    image(EM_X86_64, info, abbrev)
}

/// Builds the image [`scale`] does, stating another machine.
///
/// # Arguments
///
/// * `machine` - `e_machine`.
/// * `info` - `.debug_info`.
/// * `abbrev` - `.debug_abbrev`.
///
/// # Returns
///
/// The image's bytes.
fn image(machine: u16, info: &[u8], abbrev: &[u8]) -> Vec<u8> {
    elfgen::build(
        ET_EXEC,
        machine,
        0x1000,
        &[
            Sec::new(".text", PROGBITS, AX, 0x1000, TEXT.to_vec()),
            Sec::new(".debug_info", PROGBITS, 0, 0x2000, info.to_vec()),
            Sec::new(".debug_abbrev", PROGBITS, 0, 0x3000, abbrev.to_vec()),
            Sec::new(".debug_str", PROGBITS, 0, 0x4000, STR.to_vec()),
        ],
    )
}

/// The local a compiler placed under `rbp` lands on its frame slot: the
/// frame base is a word under the entry stack pointer, so `rbp - 8` is
/// slot `-0x10`.
#[test]
fn a_compiled_local_lands_on_its_frame_slot() {
    let p = Program::from_bytes("scale.elf".into(), scale(&INFO, &ABBREV)).expect("it loads");
    let f = p
        .debug_functions
        .iter()
        .find(|d| d.low_pc == 0x1000)
        .expect("the debug information states scale");
    assert_eq!(f.name, "scale");
    assert_eq!(f.locals.get(&-0x10).map(String::as_str), Some("doubled"));
}

/// A frame base stated as `DW_OP_regx 6` (0x90, then the register) names
/// `rbp` as `DW_OP_reg6` does.
///
/// The compiled unit's one-byte frame base grows by a byte: the unit and
/// the entry's expression each state one more, and the type references
/// past it move up by one.
#[test]
fn a_regx_frame_base_names_the_frame_pointer() {
    let mut info = INFO.to_vec();
    info.splice(55..57, [0x02, 0x90, 0x06]);
    info[0] += 1;
    for at in [63, 77, 91] {
        info[at] += 1;
    }
    let p = Program::from_bytes("regx.elf".into(), scale(&info, &ABBREV)).expect("it loads");
    let locals: Vec<_> = p.debug_functions.iter().map(|d| &d.locals).collect();
    assert_eq!(locals.len(), 1);
    assert_eq!(locals[0].get(&-0x10).map(String::as_str), Some("doubled"));
}

/// The architecture a file states decides how its slots are counted: at 8 below
/// the caller's frame an arm64 function has a local, where x86-64 has the return
/// address.
///
/// The compiled unit's frame base becomes `DW_OP_call_frame_cfa` (0x9c).
#[test]
fn a_caller_frame_base_counts_as_the_architecture_does() {
    /// `EM_AARCH64`.
    const EM_AARCH64: u16 = 183;
    let mut info = INFO;
    info[56] = 0x9c;
    for (machine, slot) in [(EM_X86_64, None), (EM_AARCH64, Some(-0x08))] {
        let bytes = image(machine, &info, &ABBREV);
        let p = Program::from_bytes("cfa.elf".into(), bytes).expect("it loads");
        assert_eq!(p.debug_functions.len(), 1);
        let locals = &p.debug_functions[0].locals;
        assert_eq!(locals.keys().copied().next(), slot, "{locals:?}");
    }
}

/// The names and addresses clang states by index read as it wrote them: a
/// function with its parameter and local, a typedef, and a variable.
///
/// A reader that takes an index for a number names none of them.
#[test]
fn a_compiled_unit_resolves_its_indexes() {
    let debug = |name, addr, bytes: &[u8]| Sec::new(name, PROGBITS, 0, addr, bytes.to_vec());
    let bytes = elfgen::build(
        ET_EXEC,
        EM_X86_64,
        0x1000,
        &[
            Sec::new(".text", PROGBITS, AX, 0x1000, dwarf5_unit::TEXT.to_vec()),
            Sec::new(".data", PROGBITS, WA, 0x2000, dwarf5_unit::DATA.to_vec()),
            debug(".debug_abbrev", 0x3000, &dwarf5_unit::ABBREV),
            debug(".debug_info", 0x4000, &dwarf5_unit::INFO),
            debug(".debug_str_offsets", 0x5000, &dwarf5_unit::STR_OFFSETS),
            debug(".debug_str", 0x6000, dwarf5_unit::STR),
            debug(".debug_addr", 0x7000, &dwarf5_unit::ADDR),
        ],
    );
    let p = Program::from_bytes("scale.elf".into(), bytes).expect("it loads");
    let [f] = p.debug_functions.as_slice() else {
        panic!("one function: {:?}", p.debug_functions);
    };
    assert_eq!((f.low_pc, f.name.as_str()), (0x1000, "scale"));
    assert_eq!(f.parameters.len(), 1);
    assert_eq!(f.parameters[0].name, "amount");
    assert_eq!(f.return_type.as_deref(), Some("int"));
    assert_eq!(f.locals, [(-0x10, "doubled".to_owned())].into());
    assert_eq!(
        p.debug_typedefs,
        [("width_t".to_owned(), "unsigned int".to_owned())].into()
    );
    let [limit] = p.debug_globals.as_slice() else {
        panic!("one variable: {:?}", p.debug_globals);
    };
    assert_eq!((limit.name.as_str(), limit.addr), ("limit", Some(0x2000)));
    assert_eq!(limit.type_name.as_deref(), Some("width_t"));
}
