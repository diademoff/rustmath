//! Independent TCB verifiers for finite root-set (`check_roots`) and
//! empty-set (`check_no_solution`) conclusions in extended trig problems.
//!
//! Strictly enforces `Proved` vs `Numeric` honesty: `Proved` returns `true`
//! ONLY on exact symbolic proofs (never on numeric grid scans).

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, FuncKind, RelOp, Root, Step, StepKind, SymbolId,
};

use super::super::chain_equiv::chain_equiv;
use super::super::domain_check::intrinsic_only;
use super::super::obligations::VerificationContext;
use super::box_range::{tcb_extract_box, tcb_range_bound};
use super::util::{
    tcb_compute_period, tcb_eval_const, tcb_eval_var, tcb_guards, tcb_has_trig_or_inv,
    tcb_has_var_trig, tcb_period_f64, tcb_point_satisfies, tcb_scan_roots,
};

/// Independently verifies finite `Answer::RootSet` conclusions.
pub(crate) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !tcb_has_trig_or_inv(ctx.original_problem)
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return false;
    }
    let Some(Answer::RootSet { roots, .. }) = ctx.answer else {
        return false;
    };
    if roots.is_empty() || roots.len() > 64 || ctx.target_vars.len() != 1 {
        return false;
    }
    let var = &ctx.target_vars[0];
    let Some((eqs, ineqs)) = split_univar(ctx.original_problem, var) else {
        return false;
    };
    let guards = tcb_guards(ctx.original_problem);
    let Some(vals) = verify_distinct_roots(roots, &eqs, &ineqs, &guards, var) else {
        return false;
    };
    if step.confidence == Confidence::Proved {
        return exact_roots_complete(ctx.original_problem, &eqs, var, &vals);
    }
    let Some(fbox) = tcb_extract_box(ctx.original_problem, var) else {
        return false;
    };
    if vals
        .iter()
        .any(|&x| x < fbox.lo - 1e-6 || x > fbox.hi + 1e-6)
    {
        return false;
    }
    tcb_scan_roots(&eqs, &ineqs, &guards, var, fbox.lo, fbox.hi).is_some_and(|sc| {
        sc.iter()
            .all(|&rx| vals.iter().any(|&v| (v - rx).abs() < 5e-4))
    })
}

fn verify_distinct_roots(
    roots: &[Root],
    eqs: &[&Expr],
    ineqs: &[&Expr],
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    var: &SymbolId,
) -> Option<Vec<f64>> {
    let mut vals = Vec::with_capacity(roots.len());
    for r in roots {
        if !r.expr.free_symbols().is_empty() {
            return None;
        }
        let x = tcb_eval_const(&r.expr)?;
        if !tcb_point_satisfies(eqs, ineqs, guards, var, x) {
            return None;
        }
        if vals.iter().any(|&p: &f64| (p - x).abs() < 1e-5) {
            return None;
        }
        vals.push(x);
    }
    Some(vals)
}

fn exact_roots_complete(problem: &Expr, eqs: &[&Expr], var: &SymbolId, vals: &[f64]) -> bool {
    if eqs.len() == 1
        && vals.len() == 1
        && let Expr::Rel(RelOp::Eq, l, r) = eqs[0]
        && let (Some(lb), Some(rb)) = (tcb_range_bound(l, var, 0), tcb_range_bound(r, var, 0))
        && ((lb.lo - rb.hi).abs() < 1e-9 || (rb.lo - lb.hi).abs() < 1e-9)
        && has_linear_abs_zero_at(problem, var, vals[0])
    {
        return true;
    }
    if !tcb_has_var_trig(problem, var) && eqs.len() == 1 {
        let guards = tcb_guards(problem);
        let lo = vals.iter().copied().fold(-50.0f64, f64::min) - 50.0;
        let hi = vals.iter().copied().fold(50.0f64, f64::max) + 50.0;
        if let Some(scanned) = tcb_scan_roots(eqs, &[], &guards, var, lo, hi) {
            return scanned
                .iter()
                .all(|&rx| vals.iter().any(|&v| (v - rx).abs() < 5e-4));
        }
    }
    false
}

fn has_linear_abs_zero_at(expr: &Expr, var: &SymbolId, x0: f64) -> bool {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
        && tcb_eval_var(&a[0], var, x0).is_some_and(|v| v.abs() < 1e-8)
        && tcb_eval_var(&a[0], var, x0 + 1.0).is_some_and(|v| v.abs() > 1e-6)
    {
        return true;
    }
    expr.any_child(|c| has_linear_abs_zero_at(c, var, x0))
}

/// Independently verifies `Answer::NoSolution` conclusions (`Obligation::NoSolutionProof`).
pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !tcb_has_trig_or_inv(ctx.original_problem)
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return false;
    }
    if !matches!(
        ctx.answer,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real
        })
    ) || ctx.target_vars.len() != 1
    {
        return false;
    }
    let var = &ctx.target_vars[0];
    if exact_no_solution_proof(ctx.original_problem, var) {
        return true;
    }
    step.confidence == Confidence::Numeric && numeric_no_solution_scan(ctx.original_problem, var)
}

/// Exact symbolic proofs that a 1-variable problem has no real solution.
pub(super) fn exact_no_solution_proof(problem: &Expr, var: &SymbolId) -> bool {
    if let Some(fbox) = tcb_extract_box(problem, var)
        && fbox.lo > fbox.hi + 1e-9
    {
        return true;
    }
    let Expr::Rel(op, l, r) = problem else {
        return false;
    };
    let (Some(lb), Some(rb)) = (tcb_range_bound(l, var, 0), tcb_range_bound(r, var, 0)) else {
        return false;
    };
    match op {
        RelOp::Eq => {
            if lb.lo > rb.hi + 1e-9 || rb.lo > lb.hi + 1e-9 {
                return true;
            }
            if ((lb.lo - rb.hi).abs() < 1e-9 || (rb.lo - lb.hi).abs() < 1e-9)
                && let Some(x0) = find_unique_abs_zero_f64(problem, var)
            {
                return !tcb_point_satisfies(&[problem], &[], &tcb_guards(problem), var, x0);
            }
            false
        }
        RelOp::Lt | RelOp::Le => lb.lo > rb.hi + 1e-9,
        RelOp::Gt | RelOp::Ge => lb.hi < rb.lo - 1e-9,
        RelOp::Neq => false,
    }
}

fn find_unique_abs_zero_f64(expr: &Expr, var: &SymbolId) -> Option<f64> {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
    {
        let (f0, f1, f2) = (
            tcb_eval_var(&a[0], var, 0.0)?,
            tcb_eval_var(&a[0], var, 1.0)?,
            tcb_eval_var(&a[0], var, 2.0)?,
        );
        let slope = f1 - f0;
        if slope.abs() > 1e-9 && ((f2 - f1) - slope).abs() < 1e-8 {
            return Some(-f0 / slope);
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_unique_abs_zero_f64(x, var))
        }
        Expr::Pow(b, e) | Expr::Rel(_, b, e) => {
            find_unique_abs_zero_f64(b, var).or_else(|| find_unique_abs_zero_f64(e, var))
        }
        _ => None,
    }
}

pub(super) fn numeric_no_solution_scan(problem: &Expr, var: &SymbolId) -> bool {
    let guards = tcb_guards(problem);
    let (lo, hi) = if let Some(p) = tcb_compute_period(problem, var)
        && let Some(pf) = tcb_period_f64(&p)
        && pf > 1e-9
        && pf <= 200.0
    {
        (0.0, pf)
    } else if let Some(fbox) = tcb_extract_box(problem, var)
        && fbox.lo <= fbox.hi + 1e-9
        && fbox.hi - fbox.lo <= 200.0
    {
        (fbox.lo, fbox.hi)
    } else {
        return false;
    };
    if let Some((eqs, ineqs)) = split_univar(problem, var) {
        return tcb_scan_roots(&eqs, &ineqs, &guards, var, lo, hi).is_some_and(|rs| rs.is_empty());
    }
    let Expr::Rel(op @ (RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge), l, r) = problem else {
        return false;
    };
    !super::scan::tcb_ineq_holds_outside((*op, l, r), &guards, var, (lo, hi), &[])
}

fn split_univar<'a>(problem: &'a Expr, var: &SymbolId) -> Option<(Vec<&'a Expr>, Vec<&'a Expr>)> {
    let syms = problem.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return None;
    }
    match problem {
        Expr::Rel(RelOp::Eq, _, _) => Some((vec![problem], Vec::new())),
        Expr::System(items) if (2..=6).contains(&items.len()) => {
            let (mut eqs, mut ineqs) = (Vec::new(), Vec::new());
            for item in items {
                match item {
                    Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
                    Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq, _, _) => {
                        ineqs.push(item);
                    }
                    _ => return None,
                }
            }
            (!eqs.is_empty()).then_some((eqs, ineqs))
        }
        _ => None,
    }
}
