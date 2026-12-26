//! Independent verifier for Family D1: parametric 2x2 linear systems.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, ConditionalBranch, Confidence, Domain, Expr, Obligation, RelOp,
    Step, StepKind, SymbolId, VerifyFailure,
};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::eval::eval_diff_is_zero;
use super::super::obligations::VerificationContext;
use super::super::param_verify::check_partition_ctx;
use super::super::sturm::real_root_count;
use super::v43_param_ext_verify_match::{decode_param_constraints, region_witnesses_tcb};
use super::v43_param_ext_verify_sys_quad::{
    v_extract_quad_sys2, v_has_xy, verify_numeric_quad_branch, verify_quad_branch,
};
use super::v43_param_ext_verify_util::{v_certified_roots, v_diff_expr, v_mp_to_uni};

struct VLinSys2 {
    vars: [SymbolId; 2],
    param: SymbolId,
    a: [[UniPoly; 2]; 2],
    b: [UniPoly; 2],
}

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
    {
        return None;
    }
    let Expr::System(eqs) = ctx.original_problem else {
        return None;
    };
    if eqs.len() != 2 || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _))) {
        return None;
    }
    if matches!(step.obligation, Obligation::ParametricCaseSplit) {
        return verify_top_sys_split(ctx, eqs);
    }
    verify_sys_branch_or_uniform(ctx, eqs)
}

pub(super) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Option<VerifyFailure>> {
    let last = branch.steps.last()?;
    if last.rule.as_str() != "param_v43_quad_case" {
        return None;
    }
    let Expr::System(eqs) = ctx.original_problem else {
        return None;
    };
    if eqs.len() != 2 || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _))) {
        return None;
    }
    verify_sys_branch_or_uniform(ctx, eqs).map(Result::err)
}

fn verify_top_sys_split(
    ctx: &VerificationContext<'_>,
    eqs: &[Expr],
) -> Option<Result<Confidence, VerifyFailure>> {
    let (vars, param) = detect_sys_vars(ctx)?;
    let is_lin = v_extract_lin_sys2(eqs, &vars, &param).is_some();
    let is_quad = !is_lin && v_extract_quad_sys2(eqs, &vars, &param).is_some();
    if !is_lin && !is_quad {
        return None;
    }
    if let Some(fail) = check_partition_ctx(ctx) {
        return Some(Err(fail));
    }
    Some(Ok(Confidence::Proved))
}

fn verify_sys_branch_or_uniform(
    ctx: &VerificationContext<'_>,
    eqs: &[Expr],
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.target_vars.len() != 2 {
        return None;
    }
    let mut vars = [ctx.target_vars[0].clone(), ctx.target_vars[1].clone()];
    vars.sort();
    let param = detect_param_opt(ctx.original_problem, &vars);
    if let Some(p) = &param {
        if let Some(sys) = v_extract_lin_sys2(eqs, &vars, p) {
            return Some(verify_lin_branch(ctx, &sys));
        }
        if let Some(qs) = v_extract_quad_sys2(eqs, &vars, p) {
            return Some(verify_quad_branch(ctx, &qs));
        }
        return None;
    }
    verify_numeric_quad_branch(ctx, eqs, &vars)
}

fn detect_sys_vars(ctx: &VerificationContext<'_>) -> Option<([SymbolId; 2], SymbolId)> {
    if ctx.target_vars.len() != 2 {
        return None;
    }
    let mut vars = [ctx.target_vars[0].clone(), ctx.target_vars[1].clone()];
    vars.sort();
    let param = detect_param_opt(ctx.original_problem, &vars)?;
    Some((vars, param))
}

fn detect_param_opt(problem: &Expr, vars: &[SymbolId; 2]) -> Option<SymbolId> {
    let mut syms = problem.free_symbols();
    syms.remove(&vars[0]);
    syms.remove(&vars[1]);
    (syms.len() == 1).then(|| syms.into_iter().next()).flatten()
}

fn v_extract_lin_sys2(eqs: &[Expr], vars: &[SymbolId; 2], param: &SymbolId) -> Option<VLinSys2> {
    let mut rows = Vec::with_capacity(2);
    let mut rhs = Vec::with_capacity(2);
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let diff = v_diff_expr(l, r);
        let poly = if let Ok(Some(mp)) = MultiPoly::from_expr(&diff) {
            mp
        } else {
            let (n, d) = extract_multivar_rational(&diff).ok()??;
            if d.degree_in(&vars[0]) > 0 || d.degree_in(&vars[1]) > 0 {
                return None;
            }
            n
        };
        if poly.degree_in(&vars[0]) > 1 || poly.degree_in(&vars[1]) > 1 || v_has_xy(&poly, vars) {
            return None;
        }
        let c0 = poly.coeffs_in(&vars[0]);
        let a0 = v_mp_to_uni(c0.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
        let rem = c0.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let c1 = rem.coeffs_in(&vars[1]);
        let a1 = v_mp_to_uni(c1.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
        let cst = v_mp_to_uni(c1.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
        rows.push([a0, a1]);
        rhs.push(cst.checked_neg().ok()?);
    }
    Some(VLinSys2 {
        vars: vars.clone(),
        param: param.clone(),
        a: [rows.remove(0), rows.remove(0)],
        b: [rhs.remove(0), rhs.remove(0)],
    })
}

fn verify_lin_branch(
    ctx: &VerificationContext<'_>,
    sys: &VLinSys2,
) -> Result<Confidence, VerifyFailure> {
    let det = sys.a[0][0]
        .checked_mul(&sys.a[1][1])
        .ok()
        .and_then(|p| {
            p.checked_sub(&sys.a[0][1].checked_mul(&sys.a[1][0]).ok()?)
                .ok()
        })
        .ok_or(VerifyFailure::SystemRankMismatch)?;
    let dx = sys.b[0]
        .checked_mul(&sys.a[1][1])
        .ok()
        .and_then(|p| {
            p.checked_sub(&sys.a[0][1].checked_mul(&sys.b[1]).ok()?)
                .ok()
        })
        .ok_or(VerifyFailure::SystemRankMismatch)?;
    let dy = sys.a[0][0]
        .checked_mul(&sys.b[1])
        .ok()
        .and_then(|p| {
            p.checked_sub(&sys.b[0].checked_mul(&sys.a[1][0]).ok()?)
                .ok()
        })
        .ok_or(VerifyFailure::SystemRankMismatch)?;
    match ctx.answer {
        Some(Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        }) if free_vars.is_empty() => {
            verify_cramer_unique(ctx.active_domain, sys, &det, &dx, &dy, assignments)
        }
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => verify_det_zero_inconsistent(ctx.active_domain, &sys.param, &det, &dx, &dy),
        _ => Err(VerifyFailure::SystemRankMismatch),
    }
}

fn verify_cramer_unique(
    domain: &Domain,
    sys: &VLinSys2,
    det: &UniPoly,
    dx: &UniPoly,
    dy: &UniPoly,
    assignments: &BTreeMap<SymbolId, Expr>,
) -> Result<Confidence, VerifyFailure> {
    let pc =
        decode_param_constraints(domain, &sys.param).ok_or(VerifyFailure::SystemRankMismatch)?;
    let det_roots = v_certified_roots(det).ok_or(VerifyFailure::SystemRankMismatch)?;
    let wits = region_witnesses_tcb(&pc, &det_roots).ok_or(VerifyFailure::SystemRankMismatch)?;
    for (pt, _) in &wits {
        let dv = det
            .eval_surd(pt)
            .map_err(|_| VerifyFailure::SystemRankMismatch)?;
        if dv.is_zero() {
            return Err(VerifyFailure::SystemRankMismatch);
        }
    }
    for (idx, numer) in [(0usize, dx), (1, dy)] {
        let claimed = assignments
            .get(&sys.vars[idx])
            .ok_or(VerifyFailure::SystemRankMismatch)?;
        let expected = Expr::mul(vec![
            numer.to_expr(&sys.param),
            Expr::pow(det.to_expr(&sys.param), Expr::int(-1)),
        ]);
        if !eval_diff_is_zero(claimed, &expected) {
            return Err(VerifyFailure::SystemResidualNonZero {
                equation_index: idx,
            });
        }
    }
    if real_root_count(det).ok() == Some(0) || !pc.poly_guards.is_empty() {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::SystemRankMismatch)
    }
}

fn verify_det_zero_inconsistent(
    domain: &Domain,
    param: &SymbolId,
    det: &UniPoly,
    dx: &UniPoly,
    dy: &UniPoly,
) -> Result<Confidence, VerifyFailure> {
    let pc = decode_param_constraints(domain, param).ok_or(VerifyFailure::NoSolutionUnproved)?;
    let det_roots = v_certified_roots(det).ok_or(VerifyFailure::NoSolutionUnproved)?;
    let wits = region_witnesses_tcb(&pc, &det_roots).ok_or(VerifyFailure::NoSolutionUnproved)?;
    for (pt, _) in &wits {
        let dv = det
            .eval_surd(pt)
            .map_err(|_| VerifyFailure::NoSolutionUnproved)?;
        let vx = dx
            .eval_surd(pt)
            .map_err(|_| VerifyFailure::NoSolutionUnproved)?;
        let vy = dy
            .eval_surd(pt)
            .map_err(|_| VerifyFailure::NoSolutionUnproved)?;
        if !dv.is_zero() || (vx.is_zero() && vy.is_zero()) {
            return Err(VerifyFailure::NoSolutionUnproved);
        }
    }
    Ok(Confidence::Proved)
}
