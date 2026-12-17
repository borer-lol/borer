//! Thumb predicates and preserved registers.

use super::{ItState, Mode, decode};

/// A nested IT cannot replace the outer block's remaining conditions.
#[test]
fn an_it_cannot_restart_an_active_block() {
    use borer_engine::isa::a32::Op;

    let mut it = ItState::default();
    let first = 0xbf08u16.to_le_bytes(); // ASM: it eq
    let nested = 0xbf18u16.to_le_bytes(); // ASM: it ne
    let outer = decode(&first, 0, Mode::Thumb, &mut it).expect("it");
    assert!(matches!(outer.op, Op::It { .. }));
    assert!(it.active());
    let inner = decode(&nested, 2, Mode::Thumb, &mut it).expect("nested it");
    assert!(matches!(inner.op, Op::Invalid));
    assert!(!it.active());
}

/// A predicated return keeps the old value of every register it restores
/// when its condition fails. The PC is excluded from register lists.
#[test]
fn a_conditional_pop_reads_the_register_it_might_restore() {
    use borer_engine::isa::a32::{Reg, SP};

    let mut it = ItState::default();
    let cond = 0xbf18u16.to_le_bytes(); // ASM: it ne
    let pop = 0xbd10u16.to_le_bytes(); // ASM: pop {r4, pc}
    decode(&cond, 0, Mode::Thumb, &mut it).expect("it");
    let conditional = decode(&pop, 2, Mode::Thumb, &mut it).expect("popne");
    assert_eq!(conditional.registers().reads, [SP, Reg::R(4)]);
    let always = decode(&pop, 4, Mode::Thumb, &mut it).expect("pop");
    assert_eq!(always.registers().reads, [SP]);
}
