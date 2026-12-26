//! Independent TCB verifier dispatch, elementary/quad extraction, and critical points for Part A trig.
#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Domain, Expr, FuncKind, RelOp, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::region::{
    answers_match_tcb, extract_param_region_tcb, region_subcell_witnesses_tcb, subst_answer_tcb,
};
use super::trig_elem::build_expected_trig;
use super::trig_extra::{
    extract_inv_prod, match_sin_shift_tcb, unwrap_trig_lin_tcb, verify_sin_shift_branch,
};
use super::trig_quad::extract_trig_quad_tcb;
use super::util::{as_rat_tcb, certified_roots_tcb, flip_op};

#[derive(Clone, Debug)]
pub(super) struct VLinAngle {
    pub(super) k: Rat,
    pub(super) d_pi: Rat,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum VTrigAtom {
    Sin,
    Cos,
    Tan,
    Cot,
    SinSq,
    CosSq,
}

pub(super) enum VTrigModel {
    Elem {
        op: RelOp,
        kind: FuncKind,
        angle: VLinAngle,
        f_poly: UniPoly,
        f_expr: Expr,
    },
    SinShiftSum {
        sign: i8,
    },
    InvProdX {
        kind: FuncKind,
        shift: Rat,
        fixed_a: Option<Rat>,
    },
    InvProdParam {
        kind: FuncKind,
        root_val: Rat,
        fixed_a: Option<Rat>,
    },
    Quad {
        kind: VTrigAtom,
        angle: VLinAngle,
        a: UniPoly,
        b: UniPoly,
        c: UniPoly,
    },
}

pub(super) fn is_trig_part_a(problem: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    extract_trig_model(problem, var, Some(param)).is_some()
}

pub(super) fn trig_crit_points(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Rat>> {
    let m = extract_trig_model(problem, var, Some(param))?;
    collect_trig_crit(&m)
}

/// Independently verifies a Part A trig/inv-trig uniform or branch conclusion.
pub(super) fn verify_trig_answer(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let model = extract_trig_model(ctx.original_problem, var, param)?;
    let claimed = ctx.answer?;
    let ok = match param {
        None => verify_trig_0param(&model, var, claimed),
        Some(p) => verify_trig_1param(&model, ctx.active_domain, var, p, claimed),
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn verify_trig_0param(m: &VTrigModel, var: &SymbolId, claimed: &Answer) -> bool {
    let sample = match m {
        VTrigModel::InvProdX { fixed_a, .. } | VTrigModel::InvProdParam { fixed_a, .. } => {
            fixed_a.clone().unwrap_or_else(Rat::zero)
        }
        _ => Rat::zero(),
    };
    let Some(expected) = build_expected_trig(m, var, None, &sample, true) else {
        return false;
    };
    answers_match_tcb(claimed, &expected, None)
}

fn verify_trig_1param(
    m: &VTrigModel,
    domain: &Domain,
    var: &SymbolId,
    param: &SymbolId,
    claimed: &Answer,
) -> bool {
    let Some(reg) = extract_param_region_tcb(domain, param) else {
        return false;
    };
    if let VTrigModel::SinShiftSum { sign } = m {
        return verify_sin_shift_branch(*sign, &reg, var, param, claimed);
    }
    let Some(crit) = collect_trig_crit(m) else {
        return false;
    };
    let Some(wits) = region_subcell_witnesses_tcb(&reg, &crit) else {
        return false;
    };
    wits.iter().all(|(sample, at_pt)| {
        let Some(expected) = build_expected_trig(m, var, Some(param), sample, *at_pt) else {
            return false;
        };
        if *at_pt {
            let sub_claimed = subst_answer_tcb(claimed, param, sample);
            answers_match_tcb(&sub_claimed, &expected, None)
        } else {
            answers_match_tcb(claimed, &expected, Some((param, sample)))
        }
    })
}

fn extract_trig_model(
    problem: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VTrigModel> {
    let Expr::Rel(op, lhs, rhs) = problem else {
        return None;
    };
    if let Some(m) = extract_elem_trig(*op, lhs, rhs, var, param) {
        return Some(m);
    }
    if *op == RelOp::Eq {
        if let Some(m) = extract_inv_prod(lhs, rhs, var, param) {
            return Some(m);
        }
        if let Some(p) = param
            && let Some(s) = match_sin_shift_tcb(lhs, rhs, var, p)
                .or_else(|| match_sin_shift_tcb(rhs, lhs, var, p))
        {
            return Some(VTrigModel::SinShiftSum { sign: s });
        }
        return extract_trig_quad_tcb(lhs, rhs, var, param);
    }
    None
}

fn extract_elem_trig(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VTrigModel> {
    let (eff_op, kind, angle, rhs_e) = if let Some((k, a)) = unwrap_trig_lin_tcb(lhs, var)
        && !rhs.free_symbols().contains(var)
    {
        (op, k, a, rhs)
    } else if let Some((k, a)) = unwrap_trig_lin_tcb(rhs, var)
        && !lhs.free_symbols().contains(var)
    {
        (flip_op(op), k, a, lhs)
    } else {
        return None;
    };
    let f_poly = match param {
        Some(p) => {
            let u = UniPoly::from_expr(rhs_e, p).ok()??;
            if u.degree() != Some(1) {
                return None;
            }
            u
        }
        None => UniPoly::constant(as_rat_tcb(rhs_e)?),
    };
    Some(VTrigModel::Elem {
        op: eff_op,
        kind,
        angle,
        f_poly,
        f_expr: rhs_e.clone(),
    })
}

fn collect_trig_crit(m: &VTrigModel) -> Option<Vec<Rat>> {
    let mut crit = Vec::new();
    match m {
        VTrigModel::Elem { kind, f_poly, .. } => {
            if matches!(kind, FuncKind::Sin | FuncKind::Cos) && f_poly.degree() == Some(1) {
                let (m_c, c0) = (f_poly.coeff(1), f_poly.coeff(0));
                crit.push(
                    Rat::from_i64(-1)
                        .checked_sub(&c0)
                        .ok()?
                        .checked_div(&m_c)
                        .ok()?,
                );
                crit.push(Rat::one().checked_sub(&c0).ok()?.checked_div(&m_c).ok()?);
            }
        }
        VTrigModel::SinShiftSum { .. } => return Some(Vec::new()),
        VTrigModel::InvProdParam { kind, .. } => {
            crit.push(if *kind == FuncKind::Acos {
                Rat::one()
            } else {
                Rat::zero()
            });
        }
        VTrigModel::InvProdX { kind, shift, .. } => {
            let z = if *kind == FuncKind::Acos {
                Rat::one()
            } else {
                Rat::zero()
            };
            crit.push(Rat::from_i64(-1).checked_sub(shift).ok()?);
            crit.push(Rat::one().checked_sub(shift).ok()?);
            crit.push(z.checked_sub(shift).ok()?);
        }
        VTrigModel::Quad { kind, a, b, c, .. } => {
            collect_tq_crit_into(*kind, a, b, c, &mut crit)?;
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

fn collect_tq_crit_into(
    kind: VTrigAtom,
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    crit: &mut Vec<Rat>,
) -> Option<()> {
    let mut polys = vec![a.clone(), b.clone(), c.clone()];
    if !a.is_zero() {
        let four_ac = a
            .checked_mul(c)
            .ok()?
            .checked_scale(&Rat::from_i64(4))
            .ok()?;
        polys.push(b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()?);
    }
    let bs: &[i64] = match kind {
        VTrigAtom::Sin | VTrigAtom::Cos => &[-1, 0, 1],
        VTrigAtom::SinSq | VTrigAtom::CosSq => &[0, 1],
        VTrigAtom::Tan | VTrigAtom::Cot => &[],
    };
    for &bv in bs {
        let r = Rat::from_i64(bv);
        let r2 = r.checked_mul(&r).ok()?;
        let at_b = a
            .checked_scale(&r2)
            .ok()?
            .checked_add(&b.checked_scale(&r).ok()?)
            .ok()?
            .checked_add(c)
            .ok()?;
        polys.push(at_b);
    }
    for p in &polys {
        for r in certified_roots_tcb(p)? {
            if !r.b().is_zero() {
                return None;
            }
            crit.push(r.a().clone());
        }
    }
    Some(())
}
