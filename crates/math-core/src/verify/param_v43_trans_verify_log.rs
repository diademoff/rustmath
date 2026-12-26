//! Independent TCB verifier dispatch and critical points for Part A logarithmic problems.
#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Domain, Expr, RelOp, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::log_eval::build_expected_log;
use super::log_fixed::{extract_fixed_lin_log, extract_poly_log_x};
use super::log_parse::{
    extract_change_base, extract_prod_log, extract_var_base_log, matches_recip_0param_tcb,
    matches_recip_tcb,
};
use super::region::{
    answers_match_tcb, extract_param_region_tcb, region_subcell_witnesses_tcb, subst_answer_tcb,
};
use super::util::certified_roots_tcb;

pub(super) enum VLogModel {
    ProdXLog {
        shift: Rat,
        fixed_a: Option<Rat>,
    },
    ProdConstLogParam {
        root_val: Rat,
        fixed_a: Option<Rat>,
    },
    ChangeBase {
        ref_base: Rat,
        c_const: Rat,
        p_coeff: Rat,
        rhs_val: Rat,
        crit_a: Rat,
        fixed_a: Option<Rat>,
    },
    RecipLogXA {
        fixed_a: Option<Rat>,
    },
    VarBaseLin {
        op: RelOp,
        d: Rat,
        k: i64,
        fixed_a: Option<Rat>,
    },
    VarBaseSumTwo {
        op: RelOp,
        d1: Rat,
        d2: Rat,
        k: i64,
        fixed_a: Option<Rat>,
    },
    FixedLin {
        op: RelOp,
        base_gt1: bool,
        rhs_lift: Rat,
        a: UniPoly,
        b: UniPoly,
    },
    PolyLogX {
        op: RelOp,
        base_e: Expr,
        base_gt1: bool,
        a: UniPoly,
        b: UniPoly,
    },
}

pub(super) fn is_log_part_a(problem: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    extract_log_model(problem, var, Some(param)).is_some()
}

pub(super) fn log_crit_points(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Rat>> {
    let m = extract_log_model(problem, var, Some(param))?;
    collect_log_crit(&m)
}

/// Independently verifies a Part A logarithmic branch or uniform conclusion.
pub(super) fn verify_log_answer(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let model = extract_log_model(ctx.original_problem, var, param)?;
    let claimed = ctx.answer?;
    let ok = match param {
        None => verify_log_0param(&model, var, claimed),
        Some(p) => verify_log_1param(&model, ctx.active_domain, var, p, claimed),
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn verify_log_0param(model: &VLogModel, var: &SymbolId, claimed: &Answer) -> bool {
    let sample = model_fixed_a(model).unwrap_or_else(Rat::zero);
    let Some(expected) = build_expected_log(model, var, None, &sample, true) else {
        return false;
    };
    answers_match_tcb(claimed, &expected, None)
}

fn model_fixed_a(model: &VLogModel) -> Option<Rat> {
    match model {
        VLogModel::ProdXLog { fixed_a, .. }
        | VLogModel::ProdConstLogParam { fixed_a, .. }
        | VLogModel::ChangeBase { fixed_a, .. }
        | VLogModel::RecipLogXA { fixed_a }
        | VLogModel::VarBaseLin { fixed_a, .. }
        | VLogModel::VarBaseSumTwo { fixed_a, .. } => fixed_a.clone(),
        VLogModel::FixedLin { .. } | VLogModel::PolyLogX { .. } => None,
    }
}

fn verify_log_1param(
    model: &VLogModel,
    domain: &Domain,
    var: &SymbolId,
    param: &SymbolId,
    claimed: &Answer,
) -> bool {
    let Some(crit) = collect_log_crit(model) else {
        return false;
    };
    let Some(reg) = extract_param_region_tcb(domain, param) else {
        return false;
    };
    let Some(wits) = region_subcell_witnesses_tcb(&reg, &crit) else {
        return false;
    };
    wits.iter().all(|(sample, at_pt)| {
        let Some(expected) = build_expected_log(model, var, Some(param), sample, *at_pt) else {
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

fn extract_log_model(
    problem: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
    let Expr::Rel(op, lhs, rhs) = problem else {
        return None;
    };
    if *op == RelOp::Eq {
        if let Some(m) = extract_prod_log(lhs, rhs, var, param) {
            return Some(m);
        }
        if let Some(m) = extract_change_base(lhs, rhs, var, param) {
            return Some(m);
        }
        if let Some(p) = param {
            if matches_recip_tcb(lhs, rhs, var, p) || matches_recip_tcb(rhs, lhs, var, p) {
                return Some(VLogModel::RecipLogXA { fixed_a: None });
            }
        } else if let Some(a) = matches_recip_0param_tcb(lhs, rhs, var)
            .or_else(|| matches_recip_0param_tcb(rhs, lhs, var))
        {
            return Some(VLogModel::RecipLogXA { fixed_a: Some(a) });
        }
    }
    if let Some(m) = extract_var_base_log(*op, lhs, rhs, var, param) {
        return Some(m);
    }
    if let Some(m) = extract_fixed_lin_log(*op, lhs, rhs, var, param) {
        return Some(m);
    }
    extract_poly_log_x(*op, lhs, rhs, var, param)
}

fn collect_log_crit(m: &VLogModel) -> Option<Vec<Rat>> {
    let mut crit = Vec::new();
    match m {
        VLogModel::ProdXLog { shift, .. } => {
            crit.push(shift.neg_val());
            crit.push(Rat::one().checked_sub(shift).ok()?);
        }
        VLogModel::ProdConstLogParam { .. }
        | VLogModel::VarBaseLin { .. }
        | VLogModel::VarBaseSumTwo { .. } => {
            crit.push(Rat::one());
        }
        VLogModel::ChangeBase { crit_a, .. } => {
            crit.push(crit_a.clone());
            crit.push(Rat::one());
        }
        VLogModel::RecipLogXA { .. } => {
            crit.push(Rat::new(Int::one(), Int::from_i64(2)).ok()?);
            crit.push(Rat::one());
        }
        VLogModel::FixedLin { a, b, rhs_lift, .. } => {
            let b_m = b.checked_sub(&UniPoly::constant(rhs_lift.clone())).ok()?;
            push_rat_roots(&[a, b, &b_m], &mut crit)?;
        }
        VLogModel::PolyLogX { a, b, .. } => {
            push_rat_roots(&[a, b], &mut crit)?;
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

fn push_rat_roots(polys: &[&UniPoly], out: &mut Vec<Rat>) -> Option<()> {
    for p in polys {
        for r in certified_roots_tcb(p)? {
            if !r.b().is_zero() {
                return None;
            }
            out.push(r.a().clone());
        }
    }
    Some(())
}
