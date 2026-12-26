//! Exponential and logarithmic guarded trigonometric equations.

#![forbid(unsafe_code)]

#[path = "trig_v43_guarded_filter.rs"]
mod filter;

use crate::ast::{Expr, FuncKind, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::canon;

use super::exp_subst_common::has_var_exp;
use super::exp_subst_parse::{ExpReduction, reduce_exp_equation};
use super::log_eq_reduce_parse::{contains_log, reduce_log_equation};
use super::poly_extract::rat_expr;
use super::trig_v43_guarded::solve_trig_branches;

pub(super) use filter::{collect_intrinsic_guards, compute_period_pi, split_and_filter};

/// Attempts exponential or logarithmic guarded trigonometric equations.
pub(super) fn try_solve_exp_log(
    input: &Expr,
    var: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if contains_log(input) {
        let Some(branch) = try_log_branch(input, var) else {
            return Ok(None);
        };
        return solve_trig_branches(input, vec![branch], None, var);
    }
    if has_var_exp(input, var) {
        for cand in [
            input.clone(),
            rw_exp_exps(input, true),
            rw_exp_exps(input, false),
        ] {
            let Some((red, _)) = reduce_exp_equation(&cand, var) else {
                continue;
            };
            let (branches, witness) = match red {
                ExpReduction::NoSolution => (Vec::new(), None),
                ExpReduction::SingleEq(eq) => (vec![eq.clone()], Some(eq)),
                ExpReduction::MultiBranches {
                    u,
                    targets,
                    factored,
                } => {
                    let bs = targets
                        .into_iter()
                        .map(|k| Expr::rel(RelOp::Eq, u.clone(), rat_expr(&k)))
                        .collect();
                    (bs, Some(factored))
                }
            };
            if let Some(res) = solve_trig_branches(input, branches, witness, var)? {
                return Ok(Some(res));
            }
        }
    }
    Ok(None)
}

/// Extracts sub-branches when a nested branch contains a log or exp equation.
pub(super) fn try_exp_log_sub_branches(eq: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if contains_log(eq) {
        return try_log_branch(eq, var).map(|b| vec![b]);
    }
    if !has_var_exp(eq, var) {
        return None;
    }
    for cand in [eq.clone(), rw_exp_exps(eq, true), rw_exp_exps(eq, false)] {
        if let Some((red, _)) = reduce_exp_equation(&cand, var) {
            return Some(match red {
                ExpReduction::NoSolution => Vec::new(),
                ExpReduction::SingleEq(e) => vec![e],
                ExpReduction::MultiBranches { u, targets, .. } => targets
                    .into_iter()
                    .map(|k| Expr::rel(RelOp::Eq, u.clone(), rat_expr(&k)))
                    .collect(),
            });
        }
    }
    None
}

fn try_log_branch(input: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Some(branch) = try_sqrt_log_sum(input) {
        return Some(branch);
    }
    if let Some(rep) = strip_unit_log(input)
        && !contains_log(&rep)
    {
        return Some(rep);
    }
    reduce_log_equation(input, var).map(|(reduced, _)| reduced)
}

fn try_sqrt_log_sum(input: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = input else {
        return None;
    };
    let Expr::Add(xs) = (match (l.as_ref(), r.as_ref()) {
        (s, Expr::Int(v)) | (Expr::Int(v), s) if v.is_zero() => s,
        _ => return None,
    }) else {
        return None;
    };
    let [a, b] = xs.as_slice() else {
        return None;
    };
    let arg = |e: &Expr| match e {
        Expr::Func(FuncKind::Sqrt, sa) => match sa.first()? {
            Expr::Func(FuncKind::Ln | FuncKind::Log10, x) if x.len() == 1 => Some(x[0].clone()),
            Expr::Func(FuncKind::Log, x) if x.len() == 2 => Some(x[0].clone()),
            _ => None,
        },
        _ => None,
    };
    let (aa, _) = (arg(a)?, arg(b)?);
    Some(Expr::rel(RelOp::Eq, aa, Expr::int(1)))
}

fn strip_unit_log(expr: &Expr) -> Option<Expr> {
    fn walk(e: &Expr, ch: &mut bool) -> Expr {
        match e {
            Expr::Func(FuncKind::Log, a) if a.len() == 2 && is_unit_trig(&a[0]) => {
                *ch = true;
                Expr::int(0)
            }
            Expr::Func(FuncKind::Ln | FuncKind::Log10, a)
                if a.len() == 1 && is_unit_trig(&a[0]) =>
            {
                *ch = true;
                Expr::int(0)
            }
            Expr::Add(xs) => Expr::add(xs.iter().map(|x| walk(x, ch)).collect()),
            Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| walk(x, ch)).collect()),
            Expr::Rel(op, a, b) => Expr::rel(*op, walk(a, ch), walk(b, ch)),
            o => o.clone(),
        }
    }
    let mut ch = false;
    let out = walk(expr, &mut ch);
    ch.then_some(out)
}

fn is_unit_trig(e: &Expr) -> bool {
    if canon(e).ok() == Some(Expr::int(1)) {
        return true;
    }
    let Expr::Add(xs) = e else {
        return false;
    };
    let [a, b] = xs.as_slice() else {
        return false;
    };
    fn sq(x: &Expr) -> Option<(FuncKind, &Expr)> {
        match x {
            Expr::Pow(base, p) if matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) => {
                match base.as_ref() {
                    Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
                        Some((*k, &args[0]))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    matches!(
        (sq(a), sq(b)),
        (Some((FuncKind::Sin, u)), Some((FuncKind::Cos, v)))
            | (Some((FuncKind::Cos, u)), Some((FuncKind::Sin, v)))
            if u == v
    )
}

fn rw_exp_exps(e: &Expr, to_sin: bool) -> Expr {
    match e {
        Expr::Pow(b, p) if b.free_symbols().is_empty() => {
            let rw = rw_trig_exp(p, to_sin);
            Expr::pow(b.as_ref().clone(), canon(&rw).unwrap_or(rw))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rw_exp_exps(x, to_sin)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rw_exp_exps(x, to_sin)).collect()),
        Expr::Rel(op, a, b) => Expr::rel(*op, rw_exp_exps(a, to_sin), rw_exp_exps(b, to_sin)),
        o => o.clone(),
    }
}

fn rw_trig_exp(e: &Expr, ts: bool) -> Expr {
    let sq = |k: FuncKind, u: Expr| Expr::pow(Expr::func(k, vec![u]), Expr::int(2));
    match e {
        Expr::Pow(b, p) if matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) => {
            match b.as_ref() {
                Expr::Func(FuncKind::Cos, a) if a.len() == 1 && ts => Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), sq(FuncKind::Sin, a[0].clone())]),
                ]),
                Expr::Func(FuncKind::Sin, a) if a.len() == 1 && !ts => Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), sq(FuncKind::Cos, a[0].clone())]),
                ]),
                _ => e.clone(),
            }
        }
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 => match &a[0] {
            Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
                (Expr::Int(v), h) | (h, Expr::Int(v)) if v.to_i64() == Some(2) => {
                    if ts {
                        Expr::add(vec![
                            Expr::int(1),
                            Expr::mul(vec![Expr::int(-2), sq(FuncKind::Sin, h.clone())]),
                        ])
                    } else {
                        Expr::add(vec![
                            Expr::mul(vec![Expr::int(2), sq(FuncKind::Cos, h.clone())]),
                            Expr::int(-1),
                        ])
                    }
                }
                _ => e.clone(),
            },
            _ => e.clone(),
        },
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rw_trig_exp(x, ts)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rw_trig_exp(x, ts)).collect()),
        o => o.clone(),
    }
}
