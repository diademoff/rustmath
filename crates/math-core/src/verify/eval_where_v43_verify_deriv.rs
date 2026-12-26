//! Independent TCB verification for embedded derivative expansion
//! (`deriv_eval_v43` steps: standalone `eval_where(Deriv, x = a)`,
//! `Rel`/`System`/`set_builder` derivative expansion, `SubProof` links, and
//! post-expansion 2x2/triangular systems).
//!
//! Strict TCB boundary: uses ONLY `verify::diff`, `domain_check`, `eval`,
//! `trig_equiv`, `calc_deriv_equiv`, and `MultiPoly`.

#![forbid(unsafe_code)]

#[path = "eval_where_v43_verify_deriv_sys.rs"]
mod deriv_sys;

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, MAX_DERIV_ORDER, Obligation, RelOp, Step, StepDetail,
    StepKind, SubProofRole, SymbolId, VerifyFailure,
};

use super::super::obligations::VerificationContext;
use super::super::{calc_deriv_equiv, diff, domain_check, domain_check_const, eval, trig_equiv};
use super::{eval_const_tcb, map_vec, val_equiv_tcb};

const MAX_DEPTH: usize = 48;

fn has_any_deriv(expr: &Expr) -> bool {
    matches!(expr, Expr::Deriv { .. }) || expr.any_child(has_any_deriv)
}

fn has_eval_where_deriv(expr: &Expr) -> bool {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "eval_where"
        && args.len() == 2
        && matches!(args[0], Expr::Deriv { .. })
    {
        return true;
    }
    expr.any_child(has_eval_where_deriv)
}

/// Verifies standalone `eval_where(Deriv(body, x, order), x = a)`.
pub(super) fn check_standalone_deriv_eval(
    ctx: &VerificationContext<'_>,
    step: &Step,
    deriv_node: &Expr,
    cond: &Expr,
) -> Result<Confidence, VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return Err(VerifyFailure::DerivativeMismatch);
    }
    let Some(expected) = expand_eval_where_deriv_tcb(deriv_node, cond) else {
        return Err(VerifyFailure::DerivativeMismatch);
    };
    let ans_ok = matches!(ctx.answer, Some(Answer::Expr(v)) if v == &step.after);
    if ans_ok && !has_any_deriv(&step.after) && side_equiv(&expected, &step.after, ctx) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}

/// Verifies embedded-derivative expansion steps and post-expansion conclusions.
pub(super) fn check_embedded_deriv(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !has_any_deriv(ctx.original_problem) {
        return None;
    }
    if step.obligation == Obligation::DerivativeCheck && step.before == *ctx.original_problem {
        if matches!(step.before, Expr::Rel(..))
            && !has_eval_where_deriv(&step.before)
            && step.before.free_symbols().len() == 1
        {
            return None;
        }
        return Some(check_step0_expansion(ctx, step));
    }
    if step.kind == StepKind::Conclusion
        && let Some(StepDetail::SubProof(sub)) = &step.detail
        && sub.role == SubProofRole::SystemEliminated
    {
        return Some(check_subproof_link(ctx, step, sub));
    }
    if step.obligation == Obligation::NonlinearSystemProof
        && step.detail.is_none()
        && matches!(ctx.original_problem, Expr::System(_))
    {
        return Some(deriv_sys::check_post_deriv_system(ctx, step));
    }
    None
}

fn check_step0_expansion(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real || has_any_deriv(&step.after) {
        return Err(VerifyFailure::DerivativeMismatch);
    }
    let expected =
        expected_expanded_problem(ctx.original_problem).ok_or(VerifyFailure::DerivativeMismatch)?;
    if problem_equiv(&expected, &step.after, ctx) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}

fn check_subproof_link(
    ctx: &VerificationContext<'_>,
    step: &Step,
    sub: &crate::ast::SubProof,
) -> Result<Confidence, VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.before != sub.problem
        || ctx.answer != Some(&sub.answer)
        || sub.target_vars != ctx.target_vars
        || has_any_deriv(&sub.problem)
    {
        return Err(VerifyFailure::DerivativeMismatch);
    }
    let expected =
        expected_expanded_problem(ctx.original_problem).ok_or(VerifyFailure::DerivativeMismatch)?;
    if problem_equiv(&expected, &sub.problem, ctx) {
        Ok(sub.confidence)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}

pub(super) fn expected_expanded_problem(problem: &Expr) -> Option<Expr> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
        && name.as_str() == "set_builder"
        && args.len() == 2
    {
        let bounds = parse_set_builder_bounds_tcb(&args[0])?;
        let exp_cond = expand_derivs_tcb(&args[1], 0)?;
        if has_any_deriv(&exp_cond) {
            return None;
        }
        return Some(attach_bounds(exp_cond, bounds));
    }
    let exp = expand_derivs_tcb(problem, 0)?;
    (!has_any_deriv(&exp)).then_some(exp)
}

fn parse_set_builder_bounds_tcb(spec: &Expr) -> Option<Vec<Expr>> {
    if matches!(spec, Expr::Symbol(_)) {
        return Some(Vec::new());
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = spec
    else {
        return None;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return None;
    }
    let Expr::Symbol(var) = &args[0] else {
        return None;
    };
    let Expr::FuncCall {
        name: set_name,
        order: 0,
        args: set_args,
    } = &args[1]
    else {
        return None;
    };
    let v = Expr::Symbol(var.clone());
    match (set_name.as_str(), set_args.as_slice()) {
        ("set_R", _) => Some(Vec::new()),
        ("interval_oo", [lo, hi]) => Some(vec![
            Expr::rel(RelOp::Gt, v.clone(), lo.clone()),
            Expr::rel(RelOp::Lt, v, hi.clone()),
        ]),
        ("interval_cc", [lo, hi]) => Some(vec![
            Expr::rel(RelOp::Ge, v.clone(), lo.clone()),
            Expr::rel(RelOp::Le, v, hi.clone()),
        ]),
        ("interval_co", [lo, hi]) => Some(vec![
            Expr::rel(RelOp::Ge, v.clone(), lo.clone()),
            Expr::rel(RelOp::Lt, v, hi.clone()),
        ]),
        ("interval_oc", [lo, hi]) => Some(vec![
            Expr::rel(RelOp::Gt, v.clone(), lo.clone()),
            Expr::rel(RelOp::Le, v, hi.clone()),
        ]),
        _ => None,
    }
}

fn attach_bounds(cond: Expr, bounds: Vec<Expr>) -> Expr {
    if bounds.is_empty() {
        return cond;
    }
    let mut items = match cond {
        Expr::System(xs) => xs,
        other => vec![other],
    };
    items.extend(bounds);
    Expr::system(items)
}

pub(super) fn expand_derivs_tcb(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "eval_where"
            && args.len() == 2
            && matches!(args[0], Expr::Deriv { .. }) =>
        {
            expand_eval_where_deriv_tcb(&args[0], &args[1])
        }
        Expr::Deriv {
            body,
            var: Some(x),
            order,
        } => {
            if *order == 0
                || *order > MAX_DERIV_ORDER
                || has_any_deriv(body)
                || matches!(body.as_ref(), Expr::Symbol(_))
                || !body.free_symbols().contains(x)
            {
                return None;
            }
            diff::differentiate_n(body, x, *order).ok()
        }
        Expr::Add(xs) => map_vec(xs, |x| expand_derivs_tcb(x, next)).map(Expr::add),
        Expr::Mul(xs) => map_vec(xs, |x| expand_derivs_tcb(x, next)).map(Expr::mul),
        Expr::System(xs) => map_vec(xs, |x| expand_derivs_tcb(x, next)).map(Expr::system),
        Expr::Func(k, xs) => map_vec(xs, |x| expand_derivs_tcb(x, next)).map(|v| Expr::func(*k, v)),
        Expr::Pow(b, e) => Some(Expr::pow(
            expand_derivs_tcb(b, next)?,
            expand_derivs_tcb(e, next)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            expand_derivs_tcb(l, next)?,
            expand_derivs_tcb(r, next)?,
        )),
        Expr::FuncCall { name, order, args } => map_vec(args, |x| expand_derivs_tcb(x, next))
            .map(|v| Expr::func_call(name.clone(), *order, v)),
        other => Some(other.clone()),
    }
}

fn expand_eval_where_deriv_tcb(deriv_node: &Expr, cond: &Expr) -> Option<Expr> {
    let Expr::Deriv { body, var, order } = deriv_node else {
        return None;
    };
    if *order == 0 || *order > MAX_DERIV_ORDER || has_any_deriv(body) {
        return None;
    }
    let (assign_var, point) = parse_assign_tcb(cond)?;
    if var.as_ref().is_some_and(|v| v != &assign_var) {
        return None;
    }
    let d = diff::differentiate_n(body, &assign_var, *order).ok()?;
    let raw = domain_check::substitute_expr(&d, &assign_var, &point);
    if point.free_symbols().is_empty() && raw.free_symbols().is_empty() {
        let body_at = domain_check::substitute_expr(body, &assign_var, &point);
        if domain_check_const::reject_unsatisfiable_const(&body_at, BaseSet::Real).is_err() {
            return None;
        }
        let val = eval_const_tcb(&raw);
        if domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real).is_err() {
            return None;
        }
        return Some(val);
    }
    Some(raw)
}

fn parse_assign_tcb(cond: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = cond else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

pub(super) fn problem_equiv(
    expected: &Expr,
    claimed: &Expr,
    ctx: &VerificationContext<'_>,
) -> bool {
    match (expected, claimed) {
        (Expr::Rel(o1, l1, r1), Expr::Rel(o2, l2, r2)) => {
            o1 == o2 && side_equiv(l1, l2, ctx) && side_equiv(r1, r2, ctx)
        }
        (Expr::System(xs), Expr::System(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| problem_equiv(x, y, ctx))
        }
        _ => side_equiv(expected, claimed, ctx),
    }
}

pub(super) fn side_equiv(expected: &Expr, claimed: &Expr, ctx: &VerificationContext<'_>) -> bool {
    val_equiv_tcb(expected, claimed)
        || eval::eval_diff_is_zero(expected, claimed)
        || trig_equiv::equivalent(expected, claimed)
        || calc_deriv_equiv::equivalent_in_domain(expected, claimed, ctx.active_domain)
}
