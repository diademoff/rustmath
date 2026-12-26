//! Variable-base reciprocal logarithm (`P(log_y(x), log_x(y)) = 0`) and
//! power-over-log (`y = f(x)/log_b(x)` into `x^y`) 2x2 system routes.
#![forbid(unsafe_code)]

use crate::ast::{
    BranchConnector, CaseItem, CaseSplitKind, Domain, Expr, FuncKind, Opts, RelOp, Solution,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::eval::{eval_const_trans, exact_eq_holds, rat_from_expr, tuple_satisfies_all};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, diff_expr, extract_tuples, mul_or_one, solve_sub_clean,
    solve_sub_var, sub_one, subproof_from,
};
use super::log_exp::has_log_or_var_exp;

/// Attempts reciprocal variable-base log and power-over-log 2x2 routes.
pub(super) fn try_solve_varbase(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if let Some(sol) = solve_varbase_recip(input, rows, vars, opts)? {
        return Ok(Some(sol));
    }
    solve_pow_over_log(input, rows, vars, opts)
}

/// Route L3: Reciprocal variable-base log row `P(log_y(x), log_x(y)) = 0`.
fn solve_varbase_recip(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let t = SymbolId::new("__t_sub");
    if vars.contains(&t) {
        return Ok(None);
    }
    for (log_idx, other_idx) in [(0, 1), (1, 0)] {
        if has_log_or_var_exp(&rows[other_idx]) {
            continue;
        }
        let Some(poly) = parse_recip_varbase_log(&rows[log_idx], vars, &t) else {
            continue;
        };
        let ext = real_roots(&poly)?;
        if ext.unresolved_real {
            return Ok(None);
        }
        let mut domain = Domain::real();
        collect_intrinsic_guards(input, &mut domain);
        if let Some((branches, tuples)) =
            run_varbase_branches(rows, &rows[other_idx], vars, &ext.roots, &domain, opts)
        {
            let detail = Some(StepDetail::CaseSplit {
                kind: CaseSplitKind::PiecewiseIntervals,
                connector: BranchConnector::Or,
                items: branches,
            });
            return Ok(Some(build_tuple_solution(
                input,
                vars.to_vec(),
                tuples,
                domain,
                "sys_v43_log_exp_varbase",
                vec![Expr::int(i64::try_from(log_idx).unwrap_or(0))],
                detail,
            )));
        }
    }
    Ok(None)
}

fn run_varbase_branches(
    rows: &[Expr],
    other: &Expr,
    vars: &[SymbolId; 2],
    roots: &[(Expr, u8)],
    domain: &Domain,
    opts: &Opts,
) -> Option<(Vec<CaseItem>, Vec<Tuple>)> {
    let (mut branches, mut out) = (Vec::new(), Vec::new());
    for (rt_expr, _) in roots {
        let rt = rat_from_expr(rt_expr)?;
        if rt.is_zero() {
            continue;
        }
        let rel = power_relation_from_rat(&vars[0], &vars[1], &rt)?;
        let sub_sol = solve_sub_clean(&Expr::system(vec![rel.clone(), other.clone()]), opts)?;
        for tup in extract_tuples(&sub_sol.answer, vars)? {
            if tuple_satisfies_all(rows, &tup, domain) {
                out.push(tup);
            }
        }
        branches.push(CaseItem::Branch {
            guard: Some(rel),
            subproof: Box::new(subproof_from(sub_sol)),
        });
    }
    (!branches.is_empty()).then_some((branches, out))
}

fn parse_recip_varbase_log(row: &Expr, vars: &[SymbolId; 2], t: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let rw = rewrite_recip_log(&diff_expr(l, r), vars, t)?;
    if rw.free_symbols().iter().any(|s| s != t) {
        return None;
    }
    let form = crate::poly::rational::extract_rational(&rw, t).ok()??;
    (!form.numer.is_zero() && form.numer.degree().is_some_and(|d| d >= 1)).then_some(form.numer)
}

fn rewrite_recip_log(e: &Expr, vars: &[SymbolId; 2], t: &SymbolId) -> Option<Expr> {
    if let Expr::Func(FuncKind::Log, xs) = e
        && xs.len() == 2
    {
        if xs[0] == Expr::Symbol(vars[0].clone()) && xs[1] == Expr::Symbol(vars[1].clone()) {
            return Some(Expr::Symbol(t.clone()));
        }
        if xs[0] == Expr::Symbol(vars[1].clone()) && xs[1] == Expr::Symbol(vars[0].clone()) {
            return Some(Expr::pow(Expr::Symbol(t.clone()), Expr::int(-1)));
        }
        return None;
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rewrite_recip_log(x, vars, t))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rewrite_recip_log(x, vars, t))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, exp) => Some(Expr::pow(
            rewrite_recip_log(b, vars, t)?,
            rewrite_recip_log(exp, vars, t)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn power_relation_from_rat(x: &SymbolId, y: &SymbolId, rt: &Rat) -> Option<Expr> {
    let (p, q) = (rt.numer().to_i64()?, rt.denom().to_i64()?);
    if q <= 0 || p == 0 || p.abs() > 6 || q > 6 {
        return None;
    }
    let lhs = pow_sym(x, q);
    if p > 0 {
        Some(Expr::rel(RelOp::Eq, lhs, pow_sym(y, p)))
    } else {
        Some(Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![lhs, pow_sym(y, -p)]),
            Expr::int(1),
        ))
    }
}

fn pow_sym(s: &SymbolId, p: i64) -> Expr {
    if p == 1 {
        Expr::Symbol(s.clone())
    } else {
        Expr::pow(Expr::Symbol(s.clone()), Expr::int(p))
    }
}

/// Route L4: `y = f(x)/log_b(x)` substituted into `x^y` -> `b^f(x)`.
fn solve_pow_over_log(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    for (iso_idx, other_idx) in [(0, 1), (1, 0)] {
        for (y_var, x_var) in [(&vars[0], &vars[1]), (&vars[1], &vars[0])] {
            let Some(y_rhs) = extract_var_def(&rows[iso_idx], y_var) else {
                continue;
            };
            let Some((f_num, log_base)) = match_div_by_log(&y_rhs, x_var) else {
                continue;
            };
            let subbed = replace_x_pow_y(&rows[other_idx], x_var, y_var, &log_base, &f_num);
            if subbed.free_symbols().contains(y_var) {
                continue;
            }
            let Some(x_sol) = solve_sub_var(&subbed, x_var, opts) else {
                continue;
            };
            let Some(x_tuples) = extract_tuples(&x_sol.answer, std::slice::from_ref(x_var)) else {
                continue;
            };
            let mut domain = Domain::real();
            collect_intrinsic_guards(input, &mut domain);
            let out = lift_pow_log_tuples(&x_tuples, rows, x_var, y_var, &y_rhs, &domain);
            let detail = Some(StepDetail::SubProof(Box::new(subproof_from(x_sol))));
            return Ok(Some(build_tuple_solution(
                input,
                vars.to_vec(),
                out,
                domain,
                "sys_v43_log_exp_powlog",
                vec![Expr::Symbol(y_var.clone())],
                detail,
            )));
        }
    }
    Ok(None)
}

fn lift_pow_log_tuples(
    x_tuples: &[Tuple],
    rows: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
    y_rhs: &Expr,
    domain: &Domain,
) -> Vec<Tuple> {
    let mut out = Vec::new();
    for xt in x_tuples {
        let Some(xv) = xt.get(x_var) else { continue };
        let yv = eval_const_trans(&sub_one(y_rhs, x_var, xv), 0);
        let mut xy = Tuple::new();
        xy.insert(x_var.clone(), xv.clone());
        xy.insert(y_var.clone(), canon(&yv).unwrap_or(yv));
        if tuple_satisfies_all(rows, &xy, domain) {
            out.push(xy);
        }
    }
    out
}

fn extract_var_def(eq: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if **l == Expr::Symbol(var.clone()) && !r.free_symbols().contains(var) {
        return Some(r.as_ref().clone());
    }
    if **r == Expr::Symbol(var.clone()) && !l.free_symbols().contains(var) {
        return Some(l.as_ref().clone());
    }
    None
}

fn match_div_by_log(expr: &Expr, x: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut base, mut rest) = (None, Vec::new());
    for item in xs {
        if base.is_none()
            && let Expr::Pow(inner, exp) = item
            && exact_eq_holds(exp, &Expr::int(-1))
            && let Expr::Func(FuncKind::Log, args) = inner.as_ref()
            && args.len() == 2
            && args[0] == Expr::Symbol(x.clone())
            && args[1].free_symbols().is_empty()
        {
            base = Some(args[1].clone());
        } else {
            rest.push(item.clone());
        }
    }
    Some((mul_or_one(rest), base?))
}

fn replace_x_pow_y(e: &Expr, x: &SymbolId, y: &SymbolId, b: &Expr, f: &Expr) -> Expr {
    if let Expr::Pow(base, exp) = e
        && **base == Expr::Symbol(x.clone())
        && **exp == Expr::Symbol(y.clone())
    {
        return Expr::pow(b.clone(), f.clone());
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| replace_x_pow_y(c, x, y, b, f)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| replace_x_pow_y(c, x, y, b, f)).collect()),
        Expr::Pow(base, exp) => Expr::pow(
            replace_x_pow_y(base, x, y, b, f),
            replace_x_pow_y(exp, x, y, b, f),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_x_pow_y(l, x, y, b, f),
            replace_x_pow_y(r, x, y, b, f),
        ),
        _ => e.clone(),
    }
}
