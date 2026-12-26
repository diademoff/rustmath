//! Inner 1-variable quadratic quantifier elimination over `R` for 2-variable
//! parametric queries (`forall y`, `exists y`, `nexists y`, `exists_uniq y`).
#![forbid(unsafe_code)]

use crate::ast::{RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ir::{BiPoly, BodyPred, QuantKind};
use super::subst::negate_op;

/// Eliminates a degree `<= 2` inner variable `v_in in R` into a `BodyPred` in `(v_out, param)`.
pub(super) fn elim_inner_quad_on_r(
    kind: QuantKind,
    poly: &MultiPoly,
    v_in: &SymbolId,
    v_out: &SymbolId,
    param: &SymbolId,
    op: RelOp,
) -> Option<BodyPred> {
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
    let a = BiPoly::from_multi(&a_mp, v_out, param)?;
    let b = BiPoly::from_multi(&b_mp, v_out, param)?;
    let c = BiPoly::from_multi(&c_mp, v_out, param)?;
    let d = BiPoly::from_multi(&d_mp, v_out, param)?;
    Some(match kind {
        QuantKind::ForAll => forall_quad_formula(op, &a, &b, &c, &d),
        QuantKind::NotExists => forall_quad_formula(negate_op(op), &a, &b, &c, &d),
        QuantKind::Exists => {
            BodyPred::Not(Box::new(forall_quad_formula(negate_op(op), &a, &b, &c, &d)))
        }
        QuantKind::ExistsUnique if op == RelOp::Eq => BodyPred::Or(vec![
            BodyPred::And(vec![poly_rel(RelOp::Eq, &a), poly_rel(RelOp::Neq, &b)]),
            BodyPred::And(vec![poly_rel(RelOp::Neq, &a), poly_rel(RelOp::Eq, &d)]),
        ]),
        QuantKind::ExistsUnique => return None,
    })
}

fn poly_rel(op: RelOp, bp: &BiPoly) -> BodyPred {
    BodyPred::RatRel {
        op,
        num: bp.clone(),
        den: BiPoly::one(),
    }
}

fn forall_quad_formula(op: RelOp, a: &BiPoly, b: &BiPoly, c: &BiPoly, d: &BiPoly) -> BodyPred {
    let deg0 = BodyPred::And(vec![
        poly_rel(RelOp::Eq, a),
        poly_rel(RelOp::Eq, b),
        poly_rel(op, c),
    ]);
    match op {
        RelOp::Gt => BodyPred::Or(vec![
            deg0,
            BodyPred::And(vec![poly_rel(RelOp::Gt, a), poly_rel(RelOp::Lt, d)]),
        ]),
        RelOp::Ge => BodyPred::Or(vec![
            deg0,
            BodyPred::And(vec![poly_rel(RelOp::Gt, a), poly_rel(RelOp::Le, d)]),
        ]),
        RelOp::Lt => BodyPred::Or(vec![
            deg0,
            BodyPred::And(vec![poly_rel(RelOp::Lt, a), poly_rel(RelOp::Lt, d)]),
        ]),
        RelOp::Le => BodyPred::Or(vec![
            deg0,
            BodyPred::And(vec![poly_rel(RelOp::Lt, a), poly_rel(RelOp::Le, d)]),
        ]),
        RelOp::Eq => deg0,
        RelOp::Neq => BodyPred::Or(vec![
            deg0,
            BodyPred::And(vec![poly_rel(RelOp::Neq, a), poly_rel(RelOp::Lt, d)]),
        ]),
    }
}
