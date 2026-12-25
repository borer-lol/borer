//! Block states drawn at random, for the tests that hold a dataflow step
//! against a plain model of it.

use crate::analysis::decompile::expr::{
    CastKind, Cc, Cond, Expr, Flags, IntCast, Key, Op, Ty, UnOp, fold, mask,
};
use crate::analysis::decompile::fcmp::FPred;
use crate::analysis::decompile::helper::Helper;
use crate::analysis::decompile::lift::{self, BLOCK_TMP, Env};
use crate::analysis::decompile::verify::Rng;
use crate::isa::x86::{ConditionCode, Register};

/// The variables the drawn environments name: slots, temporaries and
/// parameters.
const KEYS: [Key; 12] = [
    Key::Slot(-48),
    Key::Slot(-40),
    Key::Slot(-32),
    Key::Slot(-24),
    Key::Slot(-16),
    Key::Slot(-8),
    Key::Tmp(1),
    Key::Tmp(2),
    Key::Tmp(3),
    Key::Param(0),
    Key::Param(1),
    Key::Slot(8),
];

/// The register whose second byte is `ah`.
pub(super) const RAX: Key = Key::Reg(Register::RAX);

/// Returns the byte `ah` names of a value `rax` holds.
///
/// # Arguments
///
/// * `full` - The value.
pub(super) fn ah_of(full: Expr) -> Expr {
    mask(fold(Op::Shr(64), full, Expr::Const(8), 64), 0xff)
}

/// Draws a value of any form that holds variables, or a constant.
///
/// Among them are a slot read whole and a read through a computed frame
/// address that may or may not reach below its base.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `depth` - How many more levels a value may nest.
pub(super) fn drawn_value(draw: &mut Rng, depth: u8) -> Expr {
    let base = Box::new(Expr::Sp(draw.pick(&[-48, -32, -24, -8])));
    if depth == 0 {
        return match draw.below(2) {
            0 => Expr::Const(draw.pick(&[0, 1, 2, 3])),
            _ => Expr::Var(draw.pick(&KEYS)),
        };
    }
    let inner = |draw: &mut Rng| Box::new(drawn_value(draw, depth - 1));
    match draw.below(14) {
        0 => Expr::Const(draw.pick(&[0, 1, 2, 3])),
        1 => Expr::Var(draw.pick(&KEYS)),
        2 => Expr::Bin(Op::Add, inner(draw), inner(draw)),
        3 => Expr::Deref(base, Ty::U64),
        4 => {
            let index = Expr::Bin(
                Op::And,
                Box::new(Expr::Var(draw.pick(&KEYS))),
                Box::new(Expr::Const(0xff)),
            );
            Expr::Deref(Box::new(Expr::Bin(Op::Add, base, Box::new(index))), Ty::U32)
        }
        5 => {
            let index = Expr::Var(draw.pick(&KEYS));
            Expr::Deref(Box::new(Expr::Bin(Op::Add, base, Box::new(index))), Ty::U32)
        }
        6 => Expr::Un(UnOp::Neg, inner(draw)),
        7 => Expr::Sext(inner(draw), 8),
        8 => Expr::Cast(inner(draw), Ty::U32, CastKind::Int(IntCast::Trunc)),
        9 => Expr::Bitcast(inner(draw), Ty::F64),
        10 => Expr::Call("f".to_owned(), vec![*inner(draw), *inner(draw)]),
        11 => Expr::Helper(Helper::Rotl(32), vec![*inner(draw), *inner(draw)]),
        12 => Expr::Cond(Box::new(drawn_cond(draw, depth - 1))),
        _ => {
            let cond = Box::new(drawn_cond(draw, depth - 1));
            Expr::Ternary(cond, inner(draw), inner(draw))
        }
    }
}

/// Draws flags of each shape, their operands drawn values.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `depth` - How many more levels the operands may nest.
fn drawn_flags(draw: &mut Rng, depth: u8) -> Flags {
    let operand = |draw: &mut Rng| drawn_value(draw, depth);
    match draw.below(7) {
        0 => Flags::Cmp(operand(draw), operand(draw), 32),
        1 => Flags::Test(operand(draw), operand(draw), 32),
        2 => Flags::FCmp(FPred::Oeq, operand(draw), operand(draw), 64),
        3 => Flags::Shift(operand(draw), 1, operand(draw)),
        4 => Flags::Carry(operand(draw)),
        5 => Flags::Truth(operand(draw), Cc(ConditionCode::ne)),
        _ => Flags::Unknown,
    }
}

/// Draws a condition over drawn flags.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `depth` - How many more levels the operands may nest.
fn drawn_cond(draw: &mut Rng, depth: u8) -> Cond {
    Cond {
        cc: Cc(ConditionCode::e),
        flags: drawn_flags(draw, depth),
    }
}

/// Draws a float compare, whose operands are at times a temporary of the
/// block.
///
/// # Arguments
///
/// * `draw` - The generator.
fn drawn_compare(draw: &mut Rng) -> Flags {
    let operand = |draw: &mut Rng| match draw.below(6) {
        0 => Expr::Var(Key::Tmp(BLOCK_TMP)),
        _ => drawn_value(draw, 1),
    };
    Flags::Float(operand(draw), operand(draw), 64)
}

/// Draws the compare `ah` holds, the byte one of the value `rax` has, of
/// `rax` by name or of a temporary of the block.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `env` - The environment, which may know the value.
pub(super) fn drawn_ah(draw: &mut Rng, env: &Env) -> (Expr, Flags) {
    let full = match draw.below(6) {
        0 => Expr::Var(Key::Tmp(BLOCK_TMP)),
        1 => Expr::Var(RAX),
        _ => env.vals.get(&RAX).cloned().unwrap_or(Expr::Var(RAX)),
    };
    (ah_of(full), drawn_compare(draw))
}

/// Draws an environment of known values, with slot widths and, at
/// times, flags that read a variable and one that holds a frame address.
///
/// # Arguments
///
/// * `draw` - The generator.
pub(super) fn drawn_env(draw: &mut Rng) -> Env {
    let mut env = Env::unknown();
    for _ in 0..draw.below(10) {
        let k = draw.pick(&KEYS);
        env.vals.insert(k, drawn_value(draw, 2));
        if let Key::Slot(o) = k {
            env.slot_bits.insert(o, 64);
        }
    }
    if draw.below(2) == 0 {
        env.flags = drawn_flags(draw, 1);
    }
    if draw.below(2) == 0 {
        let at = env.pointers.of(&Expr::Sp(draw.pick(&[-48, -32, -24, -8])));
        env.pointers.join(draw.pick(&KEYS), at);
    }
    if draw.below(2) == 0 {
        env.status = Some(Box::new(lift::Status::new(drawn_compare(draw))));
    }
    env
}
