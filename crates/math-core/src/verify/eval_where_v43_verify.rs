//! Independent TCB verifier for `eval_where` and inline derivative expansion
//! (`deriv_eval_v43` and `eval_where_v43`).
//!
//! Strict TCB boundary: zero solver, canonicalizer, or polynomial-factorizer imports.

#![forbid(unsafe_code)]

#[path = "eval_where_v43_verify_alg.rs"]
mod alg_verify;
#[path = "eval_where_v43_verify_deriv.rs"]
mod deriv_verify;
#[path = "eval_where_v43_verify_eval.rs"]
mod tcb_eval;
#[path = "eval_where_v43_verify_trans.rs"]
mod trans_verify;

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Obligation, RelOp, Step, StepDetail, SubProof,
    SubProofRole, SymbolId, VerifyFailure,
};
use crate::num::Rat;

use super::obligations::VerificationContext;
use super::{domain_check, exact_eval};

pub(super) use tcb_eval::{
    ClaimedValues, as_small_rat_tcb, claimed_matches_vals, eval_const_tcb, eval_target_expr_tcb,
    eval_target_tcb, flatten_cond_tcb, guard_holds_tcb, half_rat_tcb, map_vec, pi_multiple_rat_tcb,
    push_unique_tcb, quad_surd_const_tcb, rat_to_expr_tcb, sub_map_tcb, val_equiv_tcb,
};

/// Verifies `eval_where` and inline derivative-expansion steps independently.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if matches!(ctx.original_problem, Expr::Deriv { .. }) {
        return None;
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = ctx.original_problem
    {
        if name.as_str() == "eval_at" {
            return None;
        }
        if name.as_str() == "eval_where" && args.len() == 2 {
            if matches!(
                step.obligation,
                Obligation::AreaCheck
                    | Obligation::NonlinearSystemProof
                    | Obligation::FunctionAnalysisCheck
                    | Obligation::NumberTheoryCheck
            ) {
                return None;
            }
            if matches!(args[0], Expr::Deriv { .. })
                && step.obligation == Obligation::DerivativeCheck
            {
                return Some(deriv_verify::check_standalone_deriv_eval(
                    ctx, step, &args[0], &args[1],
                ));
            }
            return Some(check_eval_where(ctx, step, &args[0], &args[1]));
        }
    }
    deriv_verify::check_embedded_deriv(ctx, step)
}

fn check_eval_where(
    ctx: &VerificationContext<'_>,
    step: &Step,
    target: &Expr,
    cond: &Expr,
) -> Result<Confidence, VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let claimed = extract_claimed_values(ctx, step).ok_or(VerifyFailure::NonZeroResidual)?;
    if let Some(StepDetail::SubProof(sub)) = &step.detail {
        return check_case_a_subproof(target, cond, sub, &claimed);
    }
    if check_case_a_func_def(target, cond, &claimed)
        || check_case_a_direct_assign(target, cond, &claimed)
        || alg_verify::check(target, cond, &claimed)
        || trans_verify::check(target, cond, &claimed)
    {
        return Ok(Confidence::Proved);
    }
    Err(VerifyFailure::NonZeroResidual)
}

fn extract_claimed_values<'a>(
    ctx: &'a VerificationContext<'_>,
    step: &'a Step,
) -> Option<ClaimedValues<'a>> {
    match (&step.obligation, ctx.answer) {
        (Obligation::ExprIdentity, Some(Answer::Expr(val))) if val == &step.after => {
            Some(ClaimedValues::Single(val))
        }
        (
            Obligation::DomainFilter { discarded },
            Some(Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            }),
        ) if discarded.is_empty() && !roots.is_empty() => Some(ClaimedValues::RootSet(
            roots.iter().map(|r| &r.expr).collect(),
        )),
        _ => None,
    }
}

fn check_case_a_subproof(
    target: &Expr,
    cond: &Expr,
    sub: &SubProof,
    claimed: &ClaimedValues<'_>,
) -> Result<Confidence, VerifyFailure> {
    if sub.role != SubProofRole::SystemEliminated
        || sub.domain.base_set != BaseSet::Real
        || !domain_check::intrinsic_only(&sub.domain, &sub.problem)
    {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let (eqs, guards) = flatten_cond_tcb(cond);
    let expected_prob = if eqs.len() == 1 {
        eqs[0].clone()
    } else if !eqs.is_empty() {
        Expr::system(eqs)
    } else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    if sub.problem != expected_prob {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let envs = extract_subproof_envs(sub).ok_or(VerifyFailure::NonZeroResidual)?;
    let mut expected_vals = Vec::new();
    for env in envs {
        if !guards
            .iter()
            .all(|g| guard_holds_tcb(g, &env) == Some(true))
        {
            continue;
        }
        let val = eval_target_tcb(target, &env).ok_or(VerifyFailure::NonZeroResidual)?;
        push_unique_tcb(&mut expected_vals, val);
    }
    if claimed_matches_vals(claimed, &expected_vals) {
        Ok(sub.confidence)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    }
}

fn extract_subproof_envs(sub: &SubProof) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    match &sub.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if sub.target_vars.len() == 1 => {
            let var = &sub.target_vars[0];
            Some(
                roots
                    .iter()
                    .map(|r| BTreeMap::from([(var.clone(), r.expr.clone())]))
                    .collect(),
            )
        }
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        } if free_vars.is_empty() => Some(vec![assignments.clone()]),
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => Some(tuples.clone()),
        _ => None,
    }
}

fn check_case_a_func_def(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    let ClaimedValues::Single(ans) = claimed else {
        return false;
    };
    let Some((fname, param, body)) = parse_func_def_tcb(cond) else {
        return false;
    };
    let mut replaced = false;
    let Some(expanded) = replace_func_calls_tcb(target, &fname, &param, &body, &mut replaced, 0)
    else {
        return false;
    };
    if !replaced || expanded.free_symbols().contains(&fname) {
        return false;
    }
    eval_target_expr_tcb(&expanded).is_some_and(|exp| val_equiv_tcb(&exp, ans))
}

fn parse_func_def_tcb(cond: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = cond else {
        return None;
    };
    extract_fn_lhs_tcb(l, r).or_else(|| extract_fn_lhs_tcb(r, l))
}

fn extract_fn_lhs_tcb(lhs: &Expr, rhs: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let (fname, param) = match lhs {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 => match &args[0] {
            Expr::Symbol(p) => (name.clone(), p.clone()),
            _ => return None,
        },
        Expr::Mul(items) if items.len() == 2 => match (&items[0], &items[1]) {
            (Expr::Symbol(f), Expr::Symbol(p)) => (f.clone(), p.clone()),
            _ => return None,
        },
        _ => return None,
    };
    (fname != param && !rhs.free_symbols().contains(&fname)).then(|| (fname, param, rhs.clone()))
}

fn replace_func_calls_tcb(
    expr: &Expr,
    fname: &SymbolId,
    param: &SymbolId,
    body: &Expr,
    replaced: &mut bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 48 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name == fname && args.len() == 1 => {
            let arg = replace_func_calls_tcb(&args[0], fname, param, body, replaced, next)?;
            *replaced = true;
            Some(domain_check::substitute_expr(body, param, &arg))
        }
        Expr::Mul(items)
            if items.len() == 2 && matches!(&items[0], Expr::Symbol(s) if s == fname) =>
        {
            let arg = replace_func_calls_tcb(&items[1], fname, param, body, replaced, next)?;
            *replaced = true;
            Some(domain_check::substitute_expr(body, param, &arg))
        }
        Expr::Add(xs) => map_vec(xs, |x| {
            replace_func_calls_tcb(x, fname, param, body, replaced, next)
        })
        .map(Expr::add),
        Expr::Mul(xs) => map_vec(xs, |x| {
            replace_func_calls_tcb(x, fname, param, body, replaced, next)
        })
        .map(Expr::mul),
        Expr::Func(k, xs) => map_vec(xs, |x| {
            replace_func_calls_tcb(x, fname, param, body, replaced, next)
        })
        .map(|v| Expr::func(*k, v)),
        Expr::Pow(b, e) => Some(Expr::pow(
            replace_func_calls_tcb(b, fname, param, body, replaced, next)?,
            replace_func_calls_tcb(e, fname, param, body, replaced, next)?,
        )),
        Expr::FuncCall { name, order, args } => map_vec(args, |x| {
            replace_func_calls_tcb(x, fname, param, body, replaced, next)
        })
        .map(|v| Expr::func_call(name.clone(), *order, v)),
        other => Some(other.clone()),
    }
}

fn check_case_a_direct_assign(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    let ClaimedValues::Single(ans) = claimed else {
        return false;
    };
    let (eqs, guards) = flatten_cond_tcb(cond);
    if eqs.is_empty() {
        return false;
    }
    let mut env = BTreeMap::new();
    for eq in &eqs {
        let Some((sym, val)) = extract_closed_assign_tcb(eq) else {
            return false;
        };
        if env.insert(sym, val).is_some() {
            return false;
        }
    }
    if !guards
        .iter()
        .all(|g| guard_holds_tcb(g, &env) == Some(true))
    {
        return false;
    }
    eval_target_tcb(target, &env).is_some_and(|exp| val_equiv_tcb(&exp, ans))
}

fn extract_closed_assign_tcb(eq: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (sym, rhs) = if let Expr::Symbol(s) = l.as_ref()
        && r.free_symbols().is_empty()
    {
        (s.clone(), r.as_ref())
    } else if let Expr::Symbol(s) = r.as_ref()
        && l.free_symbols().is_empty()
    {
        (s.clone(), l.as_ref())
    } else {
        return None;
    };
    let folded = eval_finite_sums_tcb(rhs, 0)?;
    Some((sym, eval_const_tcb(&folded)))
}

fn eval_finite_sums_tcb(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 48 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let lo_r = exact_eval::constant_rational(lower)?;
            let hi_r = exact_eval::constant_rational(upper)?;
            if !lo_r.is_integer() || !hi_r.is_integer() {
                return None;
            }
            let (lo, hi) = (lo_r.numer().to_i64()?, hi_r.numer().to_i64()?);
            if hi < lo || hi - lo > 64 {
                return None;
            }
            let mut acc = Rat::zero();
            for k in lo..=hi {
                let term = domain_check::substitute_expr(body, var, &Expr::int(k));
                let reduced = eval_finite_sums_tcb(&term, next)?;
                let r = exact_eval::constant_rational(&reduced)?;
                acc = acc.checked_add(&r).ok()?;
            }
            Some(rat_to_expr_tcb(&acc))
        }
        Expr::Add(xs) => map_vec(xs, |x| eval_finite_sums_tcb(x, next)).map(Expr::add),
        Expr::Mul(xs) => map_vec(xs, |x| eval_finite_sums_tcb(x, next)).map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            eval_finite_sums_tcb(b, next)?,
            eval_finite_sums_tcb(e, next)?,
        )),
        Expr::Func(k, xs) => {
            map_vec(xs, |x| eval_finite_sums_tcb(x, next)).map(|v| Expr::func(*k, v))
        }
        other => Some(other.clone()),
    }
}
