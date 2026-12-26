//! Independent TCB inner 1-variable quadratic quantifier elimination over `R`.
#![forbid(unsafe_code)]

use crate::ast::{RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ir::{VBiPoly, VPred, VQuant};
use super::subst::negate_op;

pub(super) fn elim_inner_quad_tcb(
    kind: VQuant,
    poly: &MultiPoly,
    v_in: &SymbolId,
    v_out: &SymbolId,
    param: &SymbolId,
    op: RelOp,
) -> Option<VPred> {
    let coeffs = poly.coeffs_in(v_in);
    if coeffs.keys().next_back().copied().unwrap_or(0) > 2 {
        return None;
    }
    let get = |k: u32| coeffs.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
    let (a_mp, b_mp, c_mp) = (get(2), get(1), get(0));
    let d_mp = b_mp
        .checked_mul(&b_mp)
        .ok()?
        .checked_sub(
            &a_mp
                .checked_mul(&c_mp)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let a = VBiPoly::from_multi(&a_mp, v_out, param)?;
    let b = VBiPoly::from_multi(&b_mp, v_out, param)?;
    let c = VBiPoly::from_multi(&c_mp, v_out, param)?;
    let d = VBiPoly::from_multi(&d_mp, v_out, param)?;
    Some(match kind {
        VQuant::ForAll => forall_quad_vpred(op, &a, &b, &c, &d),
        VQuant::NotExists => forall_quad_vpred(negate_op(op), &a, &b, &c, &d),
        VQuant::Exists => VPred::Not(Box::new(forall_quad_vpred(negate_op(op), &a, &b, &c, &d))),
        VQuant::ExistsUnique if op == RelOp::Eq => VPred::Or(vec![
            VPred::And(vec![vpoly_rel(RelOp::Eq, &a), vpoly_rel(RelOp::Neq, &b)]),
            VPred::And(vec![vpoly_rel(RelOp::Neq, &a), vpoly_rel(RelOp::Eq, &d)]),
        ]),
        VQuant::ExistsUnique => return None,
    })
}

fn vpoly_rel(op: RelOp, bp: &VBiPoly) -> VPred {
    VPred::RatRel {
        op,
        num: bp.clone(),
        den: VBiPoly::one(),
    }
}

fn forall_quad_vpred(op: RelOp, a: &VBiPoly, b: &VBiPoly, c: &VBiPoly, d: &VBiPoly) -> VPred {
    let deg0 = VPred::And(vec![
        vpoly_rel(RelOp::Eq, a),
        vpoly_rel(RelOp::Eq, b),
        vpoly_rel(op, c),
    ]);
    match op {
        RelOp::Gt => VPred::Or(vec![
            deg0,
            VPred::And(vec![vpoly_rel(RelOp::Gt, a), vpoly_rel(RelOp::Lt, d)]),
        ]),
        RelOp::Ge => VPred::Or(vec![
            deg0,
            VPred::And(vec![vpoly_rel(RelOp::Gt, a), vpoly_rel(RelOp::Le, d)]),
        ]),
        RelOp::Lt => VPred::Or(vec![
            deg0,
            VPred::And(vec![vpoly_rel(RelOp::Lt, a), vpoly_rel(RelOp::Lt, d)]),
        ]),
        RelOp::Le => VPred::Or(vec![
            deg0,
            VPred::And(vec![vpoly_rel(RelOp::Lt, a), vpoly_rel(RelOp::Le, d)]),
        ]),
        RelOp::Eq => deg0,
        RelOp::Neq => VPred::Or(vec![
            deg0,
            VPred::And(vec![vpoly_rel(RelOp::Neq, a), vpoly_rel(RelOp::Lt, d)]),
        ]),
    }
}
