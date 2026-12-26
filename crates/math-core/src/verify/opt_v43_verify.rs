//! Independent TCB verification entry point for v4.3.0 optimization and extrema.
//!
//! Strictly self-contained TCB verification module (independent of solver,
//! canonicalizer, and factorizer). Fails closed (`Err(...)`) on forged optimal
//! values, infeasible witnesses, missing better points, or incomplete argmin/argmax sets.

#![forbid(unsafe_code)]

#[path = "opt_v43_verify_elim.rs"]
mod elim_cert;
#[path = "opt_v43_verify_elim_ext.rs"]
mod elim_ext;
#[path = "opt_v43_verify_eval_where.rs"]
mod eval_where_cert;
#[path = "opt_v43_verify_lift.rs"]
mod lift_cert;
#[path = "opt_v43_verify_multivar.rs"]
mod multivar_cert;
#[path = "opt_v43_verify_multivar_ext.rs"]
mod multivar_ext;
#[path = "opt_v43_verify_multivar_rad.rs"]
mod multivar_rad;
#[path = "opt_v43_verify_parse.rs"]
mod parse;
#[path = "opt_v43_verify_parse_mv.rs"]
mod parse_mv;
#[path = "opt_v43_verify_poly.rs"]
mod poly_cert;
#[path = "opt_v43_verify_roots.rs"]
mod roots_cert;
#[path = "opt_v43_verify_sturm.rs"]
mod sturm_cert;
#[path = "opt_v43_verify_trans.rs"]
mod trans_cert;
#[path = "opt_v43_verify_trig.rs"]
mod trig_cert;
#[path = "opt_v43_verify_trig_poly.rs"]
mod trig_poly;
#[path = "opt_v43_verify_univar.rs"]
mod univar_cert;

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Obligation, RelOp, Step, StepDetail, StepKind,
    SubProofRole, SymbolId, VerifyFailure,
};

use super::obligations::VerificationContext;
use super::{domain_check_const, trig_v43_interval_verify};

use parse::{
    OptDomain, UnivarOpt, is_opt_expr, parse_minmax_rel, parse_set_list_opt, parse_univar_opt,
};
use parse_mv::parse_multivar_opt;

/// Verifies an optimization/extrema step, returning `None` for non-optimization problems.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !is_opt_expr(ctx.original_problem) {
        return None;
    }
    if ctx.active_domain.base_set != BaseSet::Real {
        return Some(Err(VerifyFailure::FunctionAnalysisMismatch));
    }
    if let Some(res) = check_minmax_ineq(ctx, step) {
        return Some(res);
    }
    if let Some(res) = check_compare_with_opt(ctx, step) {
        return Some(res);
    }
    let ok = match step.obligation {
        Obligation::ExprIdentity => check_expr_opt(ctx, step),
        Obligation::TrigEquationProof => check_periodic_argmin(ctx, step),
        Obligation::DomainFilter { ref discarded } if discarded.is_empty() => {
            check_rootset_argmin(ctx, step)
        }
        _ => false,
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::FunctionAnalysisMismatch)
    })
}

/// Verifies `opt_min/opt_max(set_list(...)) op rhs` and `min2/max2(a, b) op rhs`.
fn check_minmax_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (is_min, op, items, rhs) = parse_minmax_rel(ctx.original_problem)?;
    let ob_ok = matches!(
        step.obligation,
        Obligation::IntervalSignProof | Obligation::NoSolutionProof | Obligation::IdentityProof
    );
    if !ob_ok || step.kind != StepKind::Conclusion || step.before != step.after {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    let Some(StepDetail::SubProof(sub)) = step.detail.as_ref() else {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    };
    if sub.role != SubProofRole::SystemEliminated
        || sub.confidence != Confidence::Proved
        || ctx.answer != Some(&sub.answer)
    {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    let expected = build_minmax_reduction(is_min, op, &items, &rhs)?;
    Some(if sub.problem == expected {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn build_minmax_reduction(is_min: bool, op: RelOp, items: &[Expr], rhs: &Expr) -> Option<Expr> {
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let rels: Vec<Expr> = items
        .iter()
        .map(|it| Expr::rel(op, it.clone(), rhs.clone()))
        .collect();
    let is_and = matches!(
        (is_min, op),
        (true, RelOp::Gt | RelOp::Ge) | (false, RelOp::Lt | RelOp::Le)
    );
    Some(if is_and {
        Expr::system(rels)
    } else {
        Expr::func_call(SymbolId::new("union_ineq"), 0, rels)
    })
}

/// Verifies `compare_real(lhs, opt_*(...))` or `compare_real(opt_*(...), rhs)`.
fn check_compare_with_opt(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = ctx.original_problem
    else {
        return None;
    };
    if !matches!(name.as_str(), "compare" | "compare_real") || args.len() != 2 {
        return None;
    }
    let Expr::Rel(op, l2, r2) = &step.after else {
        return Some(Err(VerifyFailure::FunctionAnalysisMismatch));
    };
    if l2.as_ref() != &args[0] || r2.as_ref() != &args[1] {
        return Some(Err(VerifyFailure::FunctionAnalysisMismatch));
    }
    let opt_val = step.args.first()?;
    let (lhs_val, rhs_val) = if is_opt_expr(&args[1]) && !is_opt_expr(&args[0]) {
        if !verify_inner_opt(&args[1], opt_val, &step.args[1..], step.detail.as_ref()) {
            return Some(Err(VerifyFailure::FunctionAnalysisMismatch));
        }
        (&args[0], opt_val)
    } else if is_opt_expr(&args[0]) && !is_opt_expr(&args[1]) {
        if !verify_inner_opt(&args[0], opt_val, &step.args[1..], step.detail.as_ref()) {
            return Some(Err(VerifyFailure::FunctionAnalysisMismatch));
        }
        (opt_val, &args[1])
    } else {
        return Some(Err(VerifyFailure::FunctionAnalysisMismatch));
    };
    let ord = trig_v43_interval_verify::cmp_const_real(lhs_val, rhs_val)?;
    let want = match ord {
        Ordering::Less => RelOp::Lt,
        Ordering::Equal => RelOp::Eq,
        Ordering::Greater => RelOp::Gt,
    };
    Some(if *op == want {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::FunctionAnalysisMismatch)
    })
}

fn check_expr_opt(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if step.before != *ctx.original_problem {
        return false;
    }
    let Some(Answer::Expr(ans)) = ctx.answer else {
        return false;
    };
    if ans != &step.after {
        return false;
    }
    verify_inner_opt(
        ctx.original_problem,
        &step.after,
        &step.args,
        step.detail.as_ref(),
    )
}

/// Core recursive verifier for any expression-valued optimization problem.
fn verify_inner_opt(
    problem: &Expr,
    claimed: &Expr,
    step_args: &[Expr],
    detail: Option<&StepDetail>,
) -> bool {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    {
        if (name.as_str() == "tuple_expr"
            || (name.as_str() == "eval_where" && args.len() == 2 && is_opt_expr(&args[1])))
            && args.len() >= 2
        {
            return verify_tuple_opt(args, claimed, step_args);
        }
        if name.as_str() == "eval_where" && args.len() == 2 {
            return eval_where_cert::verify_eval_where_opt(&args[0], &args[1], claimed, step_args);
        }
    }
    if let Some(StepDetail::SubProof(sub)) = detail
        && sub.role == SubProofRole::SystemEliminated
        && sub.confidence == Confidence::Proved
        && roots_cert::verify_root_set_opt(problem, sub, claimed)
    {
        return true;
    }
    if let Some((kind, items)) = parse_set_list_opt(problem) {
        return verify_set_list_const(kind, &items, claimed);
    }
    if let Some(opt) = parse_univar_opt(problem) {
        let Some(w) = step_args.first() else {
            return false;
        };
        return if opt.kind.is_arg() {
            verify_univar_any(&opt, w, claimed, Some(core::slice::from_ref(claimed)))
        } else {
            verify_univar_any(&opt, claimed, w, None)
        };
    }
    if let Some(mv) = parse_multivar_opt(problem) {
        return multivar_cert::verify_multivar_direct(&mv, claimed, step_args)
            || elim_cert::verify_multivar_elim(&mv, claimed, step_args);
    }
    false
}

fn verify_tuple_opt(prob_items: &[Expr], claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args: c_items,
    } = claimed
    else {
        return false;
    };
    if name.as_str() != "tuple_expr"
        || c_items.len() != prob_items.len()
        || step_args.len() != prob_items.len()
    {
        return false;
    }
    prob_items
        .iter()
        .zip(c_items)
        .zip(step_args)
        .all(|((p, c), w)| verify_inner_opt(p, c, core::slice::from_ref(w), None))
}

fn verify_set_list_const(kind: parse::OptKind, items: &[Expr], claimed: &Expr) -> bool {
    if items.iter().any(|e| {
        !e.free_symbols().is_empty()
            || domain_check_const::reject_unsatisfiable_const(e, BaseSet::Real).is_err()
    }) {
        return false;
    }
    let mut best = &items[0];
    for item in &items[1..] {
        let Some(ord) = trig_v43_interval_verify::cmp_const_real(item, best) else {
            return false;
        };
        if (kind.is_min() && ord == Ordering::Less) || (!kind.is_min() && ord == Ordering::Greater)
        {
            best = item;
        }
    }
    trig_v43_interval_verify::const_eq(best, claimed)
}

fn check_periodic_argmin(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if step.kind != StepKind::Conclusion || step.before != step.after {
        return false;
    }
    let Some(Answer::PeriodicSet {
        var,
        families,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    let Some(opt) = parse_univar_opt(ctx.original_problem) else {
        return false;
    };
    let Some(val) = step.args.first() else {
        return false;
    };
    opt.kind.is_arg()
        && &opt.var == var
        && trig_cert::verify_trig_poly_global(&opt, val, None, Some(families))
}

fn check_rootset_argmin(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if step.kind != StepKind::Conclusion || step.before != step.after {
        return false;
    }
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if roots.is_empty() || roots.iter().any(|r| r.multiplicity != 1) {
        return false;
    }
    let Some(opt) = parse_univar_opt(ctx.original_problem) else {
        return false;
    };
    let Some(val) = step.args.first() else {
        return false;
    };
    let pts: Vec<Expr> = roots.iter().map(|r| r.expr.clone()).collect();
    opt.kind.is_arg() && verify_univar_any(&opt, val, &pts[0], Some(&pts))
}

/// Tries every independent 1-variable verifier certificate in deterministic order.
fn verify_univar_any(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    if opt.domain == OptDomain::Nat {
        return arg_pts.is_none() && poly_cert::verify_discrete_nat_opt(opt, val, witness);
    }
    if opt.domain == OptDomain::RealExclPoles {
        return arg_pts.is_none() && trig_cert::verify_abs_trig(opt, val, witness);
    }
    poly_cert::verify_rational_opt(opt, val, witness, arg_pts)
        || poly_cert::verify_piecewise_abs_opt(opt, val, witness, arg_pts)
        || trig_cert::verify_trig_poly_global(opt, val, Some(witness), None)
        || trig_cert::verify_trig_interval(opt, val, witness, arg_pts)
        || (arg_pts.is_none() && trig_cert::verify_abs_trig(opt, val, witness))
        || univar_cert::verify_univar_extra(opt, val, witness, arg_pts)
        || trans_cert::verify_univar_trans(opt, val, witness, arg_pts)
        || lift_cert::verify_univar_lift(opt, val, witness, arg_pts)
}
