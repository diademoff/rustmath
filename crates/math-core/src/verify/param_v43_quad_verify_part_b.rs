//! Independent TCB Part B factored polynomial & rational parametric branch
//! extraction and verification dispatch.
//!
//! Strict TCB boundary: zero `engine`, `canon::canon`, or `poly::factor` imports.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, Interval, Obligation, RelOp, Step,
    StepKind, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::super::exact_eval;
use super::super::obligations::{VerificationContext, target_symbol};
use super::alg::exact_poly_sqrt_tcb;
use super::part_b_check::{check_empty_factored, check_intervals_factored, check_roots_factored};
use super::part_b_region::extract_1d_region;

#[derive(Clone, Debug)]
pub(super) struct VLinFactor {
    pub(super) c1: MultiPoly,
    pub(super) c0: MultiPoly,
    pub(super) mult: i32,
}

#[derive(Clone, Debug)]
pub(super) struct VFactored {
    pub(super) op: RelOp,
    pub(super) zero_num: bool,
    pub(super) zero_den: bool,
    pub(super) lead_scale: Rat,
    pub(super) lead_factors: Vec<(MultiPoly, i32)>,
    pub(super) factors: Vec<VLinFactor>,
    pub(super) params: Vec<SymbolId>,
}

/// Verifies a Part B parametric branch conclusion step (`IntervalSignProof`, `NoSolutionProof`,
/// or `RootIsolation`) when the problem is a factored polynomial/rational parametric branch.
pub(super) fn verify_branch_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !branch_step_shape_ok(ctx, step) {
        return None;
    }
    let var = target_symbol(ctx, ctx.original_problem)?;
    if !has_param_constraint(ctx.active_domain, &var) {
        return None;
    }
    let vf = extract_factored_tcb(ctx.original_problem, &var)?;
    if !can_verify_region(&vf, ctx.active_domain) {
        return None;
    }
    dispatch_branch_obligation(&vf, &var, ctx.active_domain, &step.obligation, ctx.answer?)
}

fn branch_step_shape_ok(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    ctx.active_domain.base_set == BaseSet::Real
        && step.kind == StepKind::Conclusion
        && step.before == step.after
        && step.detail.is_none()
        && step.substeps.is_empty()
        && step.args.is_empty()
}

fn dispatch_branch_obligation(
    vf: &VFactored,
    var: &SymbolId,
    domain: &Domain,
    obl: &Obligation,
    answer: &Answer,
) -> Option<Result<Confidence, VerifyFailure>> {
    match (obl, answer) {
        (
            Obligation::IntervalSignProof,
            Answer::IntervalSet {
                var: a_var,
                intervals,
            },
        ) => {
            if a_var != var {
                return Some(Err(VerifyFailure::IntervalSignMismatch));
            }
            Some(match check_intervals_factored(vf, domain, intervals) {
                None => Ok(Confidence::Proved),
                Some(fail) => Err(fail),
            })
        }
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => Some(if check_empty_factored(vf, domain) == Some(true) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::NoSolutionUnproved)
        }),
        (Obligation::RootIsolation { .. }, Answer::RootSet { roots, .. }) if vf.op == RelOp::Eq => {
            Some(match check_roots_factored(vf, domain, roots) {
                None => Ok(Confidence::Proved),
                Some(fail) => Err(fail),
            })
        }
        _ => None,
    }
}

/// Fallback interval verifier for `verify::branch_ineq::check` on factored degree `>= 3`
/// and rational parametric branches.
pub(crate) fn check_branch_interval(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<VerifyFailure> {
    if domain.base_set != BaseSet::Real {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let Some(vf) = extract_factored_tcb(problem, var) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    check_intervals_factored(&vf, domain, intervals)
}

/// Fallback emptiness verifier for `verify::branch_ineq::proves_empty` on factored degree `>= 3`
/// and rational parametric branches.
pub(crate) fn proves_branch_empty(problem: &Expr, domain: &Domain, var: &SymbolId) -> Option<bool> {
    if domain.base_set != BaseSet::Real {
        return None;
    }
    let vf = extract_factored_tcb(problem, var)?;
    check_empty_factored(&vf, domain)
}

fn has_param_constraint(domain: &Domain, var: &SymbolId) -> bool {
    domain.constraints.iter().any(|c| {
        let e = match c {
            Constraint::NonZero(e)
            | Constraint::NonNegative(e)
            | Constraint::Positive(e)
            | Constraint::Negative(e)
            | Constraint::Zero(e) => e,
        };
        let syms = e.free_symbols();
        !syms.is_empty() && !syms.contains(var)
    })
}

fn can_verify_region(vf: &VFactored, domain: &Domain) -> bool {
    match vf.params.len() {
        0 => true,
        1 => extract_1d_region(domain, &vf.params[0]).is_some(),
        2..=3 => {
            vf.lead_factors.is_empty() && vf.factors.iter().all(|f| f.c1.as_constant().is_some())
        }
        _ => false,
    }
}

pub(super) fn extract_factored_tcb(problem: &Expr, var: &SymbolId) -> Option<VFactored> {
    let Expr::Rel(op, lhs, rhs) = problem else {
        return None;
    };
    let mut syms = problem.free_symbols();
    syms.remove(var);
    if syms.len() > 3 {
        return None;
    }
    let params: Vec<SymbolId> = syms.into_iter().collect();
    if rhs.as_ref() == &Expr::int(0)
        && let Some(vf) = walk_top(*op, lhs, var, &params)
    {
        return Some(vf);
    }
    if lhs.as_ref() == &Expr::int(0)
        && let Some(vf) = walk_top(flip_op(*op), rhs, var, &params)
    {
        return Some(vf);
    }
    let diff = Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]);
    let (num, den) = extract_multivar_rational(&diff).ok()??;
    let mut vf = empty_vfactored(*op, &params);
    decompose_tcb(&num, 1, var, &mut vf)?;
    if den != MultiPoly::one() {
        decompose_tcb(&den, -1, var, &mut vf)?;
    }
    Some(vf)
}

fn empty_vfactored(op: RelOp, params: &[SymbolId]) -> VFactored {
    VFactored {
        op,
        zero_num: false,
        zero_den: false,
        lead_scale: Rat::one(),
        lead_factors: Vec::new(),
        factors: Vec::new(),
        params: params.to_vec(),
    }
}

fn walk_top(op: RelOp, expr: &Expr, var: &SymbolId, params: &[SymbolId]) -> Option<VFactored> {
    let mut vf = empty_vfactored(op, params);
    walk_prod_tcb(expr, 1, var, &mut vf)?;
    Some(vf)
}

fn walk_prod_tcb(expr: &Expr, mult: i32, var: &SymbolId, vf: &mut VFactored) -> Option<()> {
    match expr {
        Expr::Mul(items) => {
            for it in items {
                walk_prod_tcb(it, mult, var, vf)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) => {
            let k = exact_eval::as_int(exp)?
                .to_i64()
                .and_then(|v| i32::try_from(v).ok())?;
            if k == 0 || k.unsigned_abs() > 8 {
                return None;
            }
            walk_prod_tcb(base, mult.checked_mul(k)?, var, vf)
        }
        other => {
            let mp = MultiPoly::from_expr(other).ok()??;
            decompose_tcb(&mp, mult, var, vf)
        }
    }
}

fn decompose_tcb(mp: &MultiPoly, mult: i32, var: &SymbolId, vf: &mut VFactored) -> Option<()> {
    if mp.is_zero() {
        if mult < 0 {
            vf.zero_den = true;
        } else {
            vf.zero_num = true;
        }
        return Some(());
    }
    if let Some(c) = mp.as_constant() {
        vf.lead_scale = vf.lead_scale.checked_mul(&c.checked_pow(mult).ok()?).ok()?;
        return Some(());
    }
    match mp.degree_in(var) {
        0 => {
            vf.lead_factors.push((mp.clone(), mult));
            Some(())
        }
        1 => {
            let cs = mp.coeffs_in(var);
            let c1 = cs.get(&1)?.clone();
            let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
            vf.factors.push(VLinFactor { c1, c0, mult });
            Some(())
        }
        2 => split_quad_tcb(mp, mult, var, vf),
        _ => None,
    }
}

fn split_quad_tcb(mp: &MultiPoly, mult: i32, var: &SymbolId, vf: &mut VFactored) -> Option<()> {
    let cs = mp.coeffs_in(var);
    let a = cs.get(&2)?.clone();
    let b = cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &a.checked_mul(&c0)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let q = exact_poly_sqrt_tcb(&disc)?;
    let two_a = a.checked_scale(&Rat::from_i64(2)).ok()?;
    let f1_c0 = b.checked_sub(&q).ok()?;
    let f2_c0 = b.checked_add(&q).ok()?;
    let x_mp = MultiPoly::var(var.clone());
    let f1 = two_a.checked_mul(&x_mp).ok()?.checked_add(&f1_c0).ok()?;
    let f2 = two_a.checked_mul(&x_mp).ok()?.checked_add(&f2_c0).ok()?;
    let expected = a
        .checked_scale(&Rat::from_i64(4))
        .ok()?
        .checked_mul(mp)
        .ok()?;
    if f1.checked_mul(&f2).ok()? != expected {
        return None;
    }
    vf.lead_scale = vf
        .lead_scale
        .checked_div(&Rat::from_i64(4).checked_pow(mult).ok()?)
        .ok()?;
    if let Some(ac) = a.as_constant() {
        vf.lead_scale = vf
            .lead_scale
            .checked_div(&ac.checked_pow(mult).ok()?)
            .ok()?;
    } else {
        vf.lead_factors.push((a, -mult));
    }
    vf.factors.push(VLinFactor {
        c1: two_a.clone(),
        c0: f1_c0,
        mult,
    });
    vf.factors.push(VLinFactor {
        c1: two_a,
        c0: f2_c0,
        mult,
    });
    Some(())
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn expr_symbols(expr: &Expr) -> BTreeSet<SymbolId> {
    expr.free_symbols()
}
