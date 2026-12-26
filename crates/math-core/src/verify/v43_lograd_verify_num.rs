//! Independent 1D numeric endpoint, root, and no-solution TCB verifier for
//! logarithmic, exponential, radical, and absolute-value relations.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Endpoint, Expr, Interval, RelOp, Root, SymbolId, VerifyFailure,
};

use super::super::obligations::VerificationContext;
use super::super::{domain_check, exact_eval, trans_const_eq_holds};
use super::eval_num::{
    EvalDiff, EvalRel, EvalVal, diff_holds, eval_const_f64, eval_diff_f64, eval_rel_f64,
};
use super::rel_holds_ord;
use super::scan::{
    NumIv, bisect_root, build_grid_probes, check_cells_and_rays, collect_domain_crits_f64,
    in_num_ivs, is_local_zero_min, nearest_gap, parse_and_validate_num_ivs, scan_missing_eq_root,
    sort_dedup_f64,
};

/// Outcome of the independent numeric & bisection verification pass.
pub(super) enum NumVerdict {
    Pass,
    Reject(VerifyFailure),
    Indeterminate,
}

/// Independently verifies `RootSet`, `IntervalSet`, or `NoSolution` via strict
/// domain checking, endpoint/boundary transitions, interior & complement probing,
/// and bisection root-completeness scanning.
pub(super) fn verify_numeric(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> NumVerdict {
    match ctx.answer {
        Some(Answer::RootSet { roots, .. }) => verify_rootset(ctx, left, right, var, roots),
        Some(Answer::IntervalSet { intervals, .. }) => {
            verify_intervalset(ctx, op, left, right, var, intervals)
        }
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => verify_no_solution(ctx, op, left, right, var),
        _ => NumVerdict::Indeterminate,
    }
}

fn verify_rootset(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    roots: &[Root],
) -> NumVerdict {
    let mut vals = Vec::with_capacity(roots.len());
    for r in roots {
        if !r.expr.free_symbols().is_empty() {
            return NumVerdict::Reject(VerifyFailure::InvalidRoot(r.expr.clone()));
        }
        let v = match eval_const_f64(&r.expr) {
            EvalVal::Ok(v) => v,
            EvalVal::OutOfDomain => {
                return NumVerdict::Reject(VerifyFailure::InvalidRoot(r.expr.clone()));
            }
            EvalVal::Overflow => return NumVerdict::Indeterminate,
        };
        if vals
            .iter()
            .any(|&p: &f64| (p - v).abs() <= 1e-7 * (1.0 + v.abs()))
        {
            return NumVerdict::Reject(VerifyFailure::InvalidRoot(r.expr.clone()));
        }
        match check_eq_root_at(ctx, left, right, var, &r.expr, v) {
            Some(true) => {}
            Some(false) => return NumVerdict::Reject(VerifyFailure::InvalidRoot(r.expr.clone())),
            None => return NumVerdict::Indeterminate,
        }
        if is_interval_neighborhood_zero(left, right, var, v) {
            return NumVerdict::Reject(VerifyFailure::VietaMismatch);
        }
        vals.push(v);
    }
    let mut master = collect_domain_crits_f64(ctx.original_problem, var);
    master.extend(vals.iter().copied());
    sort_dedup_f64(&mut master);
    if scan_missing_eq_root(left, right, var, &master, &vals) {
        return NumVerdict::Reject(VerifyFailure::VietaMismatch);
    }
    NumVerdict::Pass
}

fn check_eq_root_at(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    root_expr: &Expr,
    v: f64,
) -> Option<bool> {
    if let Some(surd) = exact_eval::constant_expr_value(root_expr) {
        let diff = Expr::add(vec![
            left.clone(),
            Expr::mul(vec![Expr::int(-1), right.clone()]),
        ]);
        if let Some(res) = exact_eval::eval_at_point(&diff, var, &surd) {
            if !res.is_zero() {
                return Some(false);
            }
            if domain_check::violated_constraint(
                ctx.active_domain,
                ctx.original_problem,
                var,
                &surd,
            )
            .is_none()
            {
                return Some(true);
            }
        }
    }
    let sl = domain_check::substitute_expr(left, var, root_expr);
    let sr = domain_check::substitute_expr(right, var, root_expr);
    if trans_const_eq_holds(&sl, &sr) {
        return match eval_rel_f64(RelOp::Eq, left, right, var, v, true) {
            EvalRel::Holds(true) => Some(true),
            EvalRel::OutOfDomain | EvalRel::Holds(false) => Some(false),
            EvalRel::Indeterminate => None,
        };
    }
    match eval_rel_f64(RelOp::Eq, left, right, var, v, true) {
        EvalRel::Holds(b) => Some(b),
        EvalRel::OutOfDomain => Some(false),
        EvalRel::Indeterminate => None,
    }
}

fn is_interval_neighborhood_zero(left: &Expr, right: &Expr, var: &SymbolId, v: f64) -> bool {
    let scale = 1.0 + v.abs();
    [-1.0_f64, 1.0].into_iter().any(|dir| {
        [1e-4, 3e-4, 1e-3].iter().all(|&h| {
            let x = v + dir * h * scale;
            matches!(eval_diff_f64(left, right, var, x, false), EvalDiff::Ok(d, mag) if d.abs() <= 1e-9 * mag)
        })
    })
}

fn verify_intervalset(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[Interval],
) -> NumVerdict {
    let Some(ivs) = parse_and_validate_num_ivs(intervals) else {
        return NumVerdict::Reject(VerifyFailure::IntervalSignMismatch);
    };
    let mut master = collect_domain_crits_f64(ctx.original_problem, var);
    for iv in &ivs {
        if iv.lo.is_finite() {
            master.push(iv.lo);
        }
        if iv.hi.is_finite() {
            master.push(iv.hi);
        }
    }
    sort_dedup_f64(&mut master);
    for (iv, num_iv) in intervals.iter().zip(&ivs) {
        if let Some(fail) = check_bound_point(
            ctx,
            op,
            left,
            right,
            var,
            iv.lower(),
            num_iv.lo,
            &ivs,
            &master,
        ) {
            return fail;
        }
        if let Some(fail) = check_bound_point(
            ctx,
            op,
            left,
            right,
            var,
            iv.upper(),
            num_iv.hi,
            &ivs,
            &master,
        ) {
            return fail;
        }
    }
    check_cells_and_rays(op, left, right, var, &ivs, &master)
}

#[allow(clippy::too_many_arguments)]
fn check_bound_point(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    bound: &Bound,
    v: f64,
    ivs: &[NumIv],
    master: &[f64],
) -> Option<NumVerdict> {
    let Endpoint::Finite(e) = bound.endpoint() else {
        return None;
    };
    let want_inc = in_num_ivs(ivs, v);
    let holds_pt = match eval_endpoint_holds(ctx, op, left, right, var, e, v) {
        Some(b) => b,
        None => return Some(NumVerdict::Indeterminate),
    };
    if holds_pt != want_inc {
        return Some(NumVerdict::Reject(VerifyFailure::IntervalSignMismatch));
    }
    let gap = nearest_gap(master, v);
    let h = (1e-3 * (1.0 + v.abs())).min(0.25 * gap);
    if h <= 1e-11 * (1.0 + v.abs()) {
        return None;
    }
    for dir in [-1.0_f64, 1.0] {
        let probe = v + dir * h;
        let expected = in_num_ivs(ivs, probe);
        match eval_rel_f64(op, left, right, var, probe, false) {
            EvalRel::Holds(got) if got != expected => {
                return Some(NumVerdict::Reject(VerifyFailure::IntervalSignMismatch));
            }
            EvalRel::OutOfDomain if expected => {
                return Some(NumVerdict::Reject(VerifyFailure::IntervalSignMismatch));
            }
            EvalRel::Indeterminate => return Some(NumVerdict::Indeterminate),
            _ => {}
        }
    }
    None
}

fn eval_endpoint_holds(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    e: &Expr,
    v: f64,
) -> Option<bool> {
    if let Some(surd) = exact_eval::constant_expr_value(e) {
        let diff = Expr::add(vec![
            left.clone(),
            Expr::mul(vec![Expr::int(-1), right.clone()]),
        ]);
        if let Some(val) = exact_eval::eval_at_point(&diff, var, &surd)
            && domain_check::violated_constraint(
                ctx.active_domain,
                ctx.original_problem,
                var,
                &surd,
            )
            .is_none()
        {
            return Some(rel_holds_ord(op, val.sign_real().ok()?));
        }
    }
    match eval_rel_f64(op, left, right, var, v, true) {
        EvalRel::Holds(b) => Some(b),
        EvalRel::OutOfDomain => Some(false),
        EvalRel::Indeterminate => None,
    }
}

fn verify_no_solution(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> NumVerdict {
    let mut master = collect_domain_crits_f64(ctx.original_problem, var);
    sort_dedup_f64(&mut master);
    for &c in &master {
        if matches!(
            eval_rel_f64(op, left, right, var, c, true),
            EvalRel::Holds(true)
        ) {
            return NumVerdict::Reject(VerifyFailure::NoSolutionUnproved);
        }
    }
    let probes = build_grid_probes(&master);
    let mut prev: Option<(f64, f64)> = None;
    for &x in &probes {
        match eval_diff_f64(left, right, var, x, false) {
            EvalDiff::Ok(d, mag) => {
                if op != RelOp::Eq && diff_holds(op, d, mag, false) {
                    return NumVerdict::Reject(VerifyFailure::NoSolutionUnproved);
                }
                if op == RelOp::Eq
                    && d.abs() <= 1e-11 * mag
                    && is_local_zero_min(left, right, var, x, d.abs())
                {
                    return NumVerdict::Reject(VerifyFailure::NoSolutionUnproved);
                }
                if let Some((px, pd)) = prev
                    && ((pd < 0.0 && d > 0.0) || (pd > 0.0 && d < 0.0))
                    && bisect_root(left, right, var, px, x, pd).is_some()
                {
                    return NumVerdict::Reject(VerifyFailure::NoSolutionUnproved);
                }
                prev = Some((x, d));
            }
            EvalDiff::OutOfDomain | EvalDiff::Overflow => prev = None,
        }
    }
    NumVerdict::Pass
}
