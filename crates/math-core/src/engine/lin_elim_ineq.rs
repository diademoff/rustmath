//! Solves mixed systems of 2 linear equations in `(x, y, a)` plus linear inequalities
//! in `(x, y, a)` for target parameter `a` (e.g. `gal_6_179`, `gal_6_180`, `gal_6_181`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Confidence, Expr, MethodId, Obligation, Opts, RelOp, Report, RuleId, Solution, Step,
    StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::verify;

use super::m2_sys_nonlinear_forms::substitute;

/// True when `input` is a mixed system of 2 linear equations and >= 1 inequalities
/// with an explicit `target_var` parameter and exactly 2 other symbols.
pub(crate) fn is_lin_elim_ineq(input: &Expr, opts: &Opts) -> bool {
    let Some(param) = opts.target_var() else {
        return false;
    };
    let Expr::System(rows) = input else {
        return false;
    };
    if rows.len() < 3 {
        return false;
    }
    let eq_count = rows
        .iter()
        .filter(|r| matches!(r, Expr::Rel(RelOp::Eq, _, _)))
        .count();
    let ineq_count = rows
        .iter()
        .filter(|r| {
            matches!(
                r,
                Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
            )
        })
        .count();
    if eq_count != 2 || ineq_count == 0 || eq_count + ineq_count != rows.len() {
        return false;
    }
    let syms: BTreeSet<SymbolId> = rows.iter().flat_map(Expr::free_symbols).collect();
    syms.len() == 3 && syms.contains(param)
}

/// Eliminates `(x, y)` via nonsingular 2x2 Cramer's rule and solves the resulting
/// inequality system in `param`.
pub(crate) fn solve(input: &Expr, opts: &Opts) -> Result<(Solution, Report), Unsupported> {
    let param = opts
        .target_var()
        .ok_or(Unsupported::OutOfScope("missing_target_var"))?;
    let Expr::System(rows) = input else {
        return Err(Unsupported::OutOfScope("invalid_lin_elim_ineq"));
    };
    let (eqs, ineqs): (Vec<&Expr>, Vec<&Expr>) = rows
        .iter()
        .partition(|r| matches!(r, Expr::Rel(RelOp::Eq, _, _)));
    if eqs.len() != 2 || ineqs.is_empty() {
        return Err(Unsupported::OutOfScope("invalid_lin_elim_ineq"));
    }
    let others: Vec<SymbolId> = rows
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter(|s| s != param)
        .collect();
    let [x, y]: [SymbolId; 2] = others
        .try_into()
        .map_err(|_| Unsupported::OutOfScope("invalid_lin_elim_ineq"))?;

    let (x_expr, y_expr) = solve_2x2_cramer(eqs[0], eqs[1], &x, &y, param)
        .ok_or(Unsupported::OutOfScope("singular_or_nonlinear_2x2"))?;
    let mut sub_ineqs = Vec::with_capacity(ineqs.len());
    for row in ineqs {
        let s1 = substitute(row, &x, &x_expr);
        let s2 = substitute(&s1, &y, &y_expr);
        sub_ineqs.push(canon(&s2)?);
    }
    let reduced = if sub_ineqs.len() == 1 {
        sub_ineqs.remove(0)
    } else {
        Expr::system(sub_ineqs)
    };
    let sub_sol = super::api::solve(&reduced, &Opts::new().with_target_var(param.clone()))?;
    if sub_sol.confidence != Confidence::Proved {
        return Err(Unsupported::OutOfScope("lin_elim_subproof_unproved"));
    }
    wrap_solution(input, param, sub_sol)
}

fn wrap_solution(
    input: &Expr,
    param: &SymbolId,
    sub_sol: Solution,
) -> Result<(Solution, Report), Unsupported> {
    let obligation = match &sub_sol.answer {
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        _ => return Err(Unsupported::OutOfScope("lin_elim_answer_kind")),
    };
    let (sub_prob, answer, domain) = (
        sub_sol.problem.clone(),
        sub_sol.answer.clone(),
        sub_sol.domain.clone(),
    );
    let subproof = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_sol.problem,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars,
        domain: sub_sol.domain,
        steps: sub_sol.steps,
        answer: sub_sol.answer,
        confidence: sub_sol.confidence,
    };
    let step0 = Step::transform(
        RuleId::new("kernel_eliminate_variable"),
        input.clone(),
        sub_prob.clone(),
        Obligation::IntervalSignProof,
        Confidence::Proved,
        Vec::new(),
    );
    let step1 = Step::conclusion(
        RuleId::new("ineq_system_intersect"),
        sub_prob.clone(),
        sub_prob,
        obligation,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(Box::new(subproof)));
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalitySystem,
        target_vars: vec![param.clone()],
        steps: vec![step0, step1],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("lin_elim_verification_failed"));
    }
    Ok((solution, report))
}

fn solve_2x2_cramer(
    eq1: &Expr,
    eq2: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(Expr, Expr)> {
    let (a1, b1, c1) = linear_row(eq1, x, y, param)?;
    let (a2, b2, c2) = linear_row(eq2, x, y, param)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let inv = det.checked_recip().ok()?;
    // a1*x + b1*y = c1, a2*x + b2*y = c2
    let dx = c1
        .checked_scale(&b2)
        .ok()?
        .checked_sub(&c2.checked_scale(&b1).ok()?)
        .ok()?;
    let dy = c2
        .checked_scale(&a1)
        .ok()?
        .checked_sub(&c1.checked_scale(&a2).ok()?)
        .ok()?;
    let x_expr = canon(&dx.checked_scale(&inv).ok()?.to_expr()).ok()?;
    let y_expr = canon(&dy.checked_scale(&inv).ok()?.to_expr()).ok()?;
    Some((x_expr, y_expr))
}

/// Parses `lhs = rhs` into `a*x + b*y = c(param)` where `a, b` are constant rationals.
fn linear_row(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(Rat, Rat, MultiPoly)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let p = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    if p.degree_in(x) > 1 || p.degree_in(y) > 1 {
        return None;
    }
    let x_terms = p.coeffs_in(x);
    let a_poly = x_terms.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let a = a_poly.as_constant()?.clone();
    let rem = x_terms.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let y_terms = rem.coeffs_in(y);
    let b_poly = y_terms.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let b = b_poly.as_constant()?.clone();
    let c_neg = y_terms.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let c = c_neg.checked_neg().ok()?;
    if c.to_expr().free_symbols().iter().any(|s| s != param) {
        return None;
    }
    Some((a, b, c))
}
