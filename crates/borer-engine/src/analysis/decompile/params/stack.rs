//! Stack movement shared by frame discovery and return-buffer checks.

use super::*;

/// Returns the stack adjustment of a non-call instruction in bytes, if known.
///
/// # Arguments
///
/// * `bitness` - The decoder width.
/// * `factory` - Reused instruction-info factory.
/// * `i` - The instruction.
pub(in crate::analysis::decompile) fn stack_step(
    bitness: u32,
    factory: &mut InstructionInfoFactory,
    i: &Instruction,
) -> Option<i64> {
    /// Largest constant an `add` or `sub` is believed to move it by.
    const ADJUST_MAX: i64 = 0x10_0000;
    if matches!(i.mnemonic(), Mnemonic::Enter | Mnemonic::Leave) {
        return None;
    }
    if i.is_stack_instruction() {
        return Some(i64::from(i.stack_pointer_increment()));
    }
    let writes_sp = factory.info(i).used_registers().iter().any(|u| {
        u.register().full_register() == Register::RSP
            && matches!(
                u.access(),
                OpAccess::Write
                    | OpAccess::ReadWrite
                    | OpAccess::CondWrite
                    | OpAccess::ReadCondWrite
            )
    });
    if !writes_sp {
        return Some(0);
    }
    let constant = || {
        i.try_immediate(1)
            .ok()
            .and_then(|v| i64::try_from(v).ok())
            .filter(|v| *v < ADJUST_MAX)
    };
    match i.mnemonic() {
        Mnemonic::Add => constant(),
        Mnemonic::Sub => constant().map(|v| -v),
        Mnemonic::Lea
            if i.memory_base().full_register() == Register::RSP
                && i.memory_index() == Register::None =>
        {
            Some(crate::disasm::displacement(i, bitness))
        }
        _ => None,
    }
}
