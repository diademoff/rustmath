//! Case A `eval_where` routes: function definitions, direct assignments
//! (with finite sums), and general solved-system `SubProof` evaluation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, MethodId, Opts, RelOp, Report, Solution,
    SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::super::deriv_eval_v43::eval_closed_with_abs;
use super::super::limits_helpers::substitute;
use super::super::poly_extract::rat_expr;
use super::{
    as_exact_rat, eval_target_at, eval_target_expr, finalize_expr_solution, finalize_values,
    flatten_cond, guard_holds, push_unique_val,
};

/// Case A entrypoint: function def -> direct assignment -> general system.
pub(super) fn try_solve_case_a(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_solve_func_def(input, target, cond)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_direct_assign(input, target, cond)? {
        return Ok(Some(res));
    }
    try_solve_system_subproof(input, target, cond, opts)
}

fn try_solve_func_def(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((fname, param, body)) = parse_func_def(cond) else {
        return Ok(None);
    };
    let mut replaced = false;
    let Some(expanded) = replace_func_calls(target, &fname, &param, &body, &mut replaced, 0) else {
        return Ok(None);
    };
    if !replaced || expanded.free_symbols().contains(&fname) {
        return Ok(None);
    }
    let Some(val) = eval_target_expr(&expanded)? else {
        return Ok(None);
    };
    Ok(finalize_expr_solution(
        input,
        MethodId::ArithmeticStandard,
        val,
        None,
    ))
}

fn parse_func_def(cond: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = cond else {
        return None;
    };
    extract_fn_lhs(l, r).or_else(|| extract_fn_lhs(r, l))
}

fn extract_fn_lhs(lhs: &Expr, rhs: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let (fname, param) = match lhs {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 => {
            let Expr::Symbol(p) = &args[0] else {
                return None;
            };
            (name.clone(), p.clone())
        }
        Expr::Mul(items) if items.len() == 2 => match (&items[0], &items[1]) {
            (Expr::Symbol(f), Expr::Symbol(p)) => (f.clone(), p.clone()),
            _ => return None,
        },
        _ => return None,
    };
    if fname == param || rhs.free_symbols().contains(&fname) {
        return None;
    }
    Some((fname, param, rhs.clone()))
}

fn replace_func_calls(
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
            let arg = replace_func_calls(&args[0], fname, param, body, replaced, next)?;
            *replaced = true;
            Some(substitute(body, param, &arg))
        }
        Expr::Mul(items)
            if items.len() == 2 && matches!(&items[0], Expr::Symbol(s) if s == fname) =>
        {
            let arg = replace_func_calls(&items[1], fname, param, body, replaced, next)?;
            *replaced = true;
            Some(substitute(body, param, &arg))
        }
        Expr::Add(xs) => replace_list(xs, fname, param, body, replaced, next, Expr::add),
        Expr::Mul(xs) => replace_list(xs, fname, param, body, replaced, next, Expr::mul),
        Expr::Func(k, xs) => replace_list(xs, fname, param, body, replaced, next, |v| {
            Expr::func(*k, v)
        }),
        Expr::Pow(b, e) => Some(Expr::pow(
            replace_func_calls(b, fname, param, body, replaced, next)?,
            replace_func_calls(e, fname, param, body, replaced, next)?,
        )),
        Expr::FuncCall { name, order, args } => {
            replace_list(args, fname, param, body, replaced, next, |v| {
                Expr::func_call(name.clone(), *order, v)
            })
        }
        other => Some(other.clone()),
    }
}

fn replace_list(
    xs: &[Expr],
    fname: &SymbolId,
    param: &SymbolId,
    body: &Expr,
    replaced: &mut bool,
    next: usize,
    build: impl FnOnce(Vec<Expr>) -> Expr,
) -> Option<Expr> {
    let out: Option<Vec<Expr>> = xs
        .iter()
        .map(|x| replace_func_calls(x, fname, param, body, replaced, next))
        .collect();
    out.map(build)
}

fn try_solve_direct_assign(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    if eqs.is_empty() {
        return Ok(None);
    }
    let mut env = BTreeMap::new();
    for eq in &eqs {
        let Some((sym, raw_val)) = extract_closed_assign(eq)? else {
            return Ok(None);
        };
        if env.insert(sym, raw_val).is_some() {
            return Ok(None);
        }
    }
    if !guards.iter().all(|g| guard_holds(g, &env) == Some(true)) {
        return Ok(None);
    }
    let Some(val) = eval_target_at(target, &env)? else {
        return Ok(None);
    };
    Ok(finalize_expr_solution(
        input,
        MethodId::ArithmeticStandard,
        val,
        None,
    ))
}

fn extract_closed_assign(eq: &Expr) -> Result<Option<(SymbolId, Expr)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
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
        return Ok(None);
    };
    let folded = eval_finite_sums(rhs, 0)?;
    let val = eval_closed_with_abs(&folded)?;
    Ok(Some((sym, val)))
}

fn eval_finite_sums(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > 48 {
        return Ok(expr.clone());
    }
    let next = depth + 1;
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => eval_one_finite_sum(expr, body, var, lower, upper, next),
        Expr::Add(xs) => fold_sum_vec(xs, next, Expr::add),
        Expr::Mul(xs) => fold_sum_vec(xs, next, Expr::mul),
        Expr::Pow(b, e) => Ok(Expr::pow(
            eval_finite_sums(b, next)?,
            eval_finite_sums(e, next)?,
        )),
        Expr::Func(k, xs) => fold_sum_vec(xs, next, |v| Expr::func(*k, v)),
        other => Ok(other.clone()),
    }
}

fn eval_one_finite_sum(
    orig: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    next: usize,
) -> Result<Expr, Unsupported> {
    let (Some(lo), Some(hi)) = (as_small_i64(lower)?, as_small_i64(upper)?) else {
        return Ok(orig.clone());
    };
    if hi < lo || hi - lo > 64 {
        return Ok(orig.clone());
    }
    let mut acc = Rat::zero();
    for k in lo..=hi {
        let term = substitute(body, var, &Expr::int(k));
        let evaled = eval_closed_with_abs(&eval_finite_sums(&term, next)?)?;
        let Some(r) = as_exact_rat(&evaled) else {
            return Ok(orig.clone());
        };
        acc = acc
            .checked_add(&r)
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    }
    Ok(rat_expr(&acc))
}

fn fold_sum_vec(
    xs: &[Expr],
    next: usize,
    build: impl FnOnce(Vec<Expr>) -> Expr,
) -> Result<Expr, Unsupported> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(eval_finite_sums(x, next)?);
    }
    Ok(build(out))
}

fn as_small_i64(expr: &Expr) -> Result<Option<i64>, Unsupported> {
    let c = canon(expr)?;
    Ok(match c {
        Expr::Int(i) => i.to_i64(),
        _ => None,
    })
}

fn try_solve_system_subproof(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    if eqs.is_empty() {
        return Ok(None);
    }
    let sub_prob = if eqs.len() == 1 {
        eqs[0].clone()
    } else {
        Expr::system(eqs)
    };
    let Ok((sub_sol, _)) = super::super::api::solve_with_report(&sub_prob, opts) else {
        return Ok(None);
    };
    if sub_sol.confidence != Confidence::Proved || sub_sol.domain.base_set != BaseSet::Real {
        return Ok(None);
    }
    let Some(envs) = extract_solution_envs(&sub_sol) else {
        return Ok(None);
    };
    let mut vals = Vec::new();
    for env in envs {
        if !guards.iter().all(|g| guard_holds(g, &env) == Some(true)) {
            continue;
        }
        let Some(v) = eval_target_at(target, &env)? else {
            return Ok(None);
        };
        push_unique_val(&mut vals, v);
    }
    let sub = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_prob,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars,
        domain: sub_sol.domain,
        steps: sub_sol.steps,
        answer: sub_sol.answer,
        confidence: sub_sol.confidence,
    };
    Ok(finalize_values(
        input,
        MethodId::SystemNonlinear,
        vals,
        Some(sub),
    ))
}

fn extract_solution_envs(sol: &Solution) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    match &sol.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if sol.target_vars.len() == 1 => {
            let var = &sol.target_vars[0];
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
