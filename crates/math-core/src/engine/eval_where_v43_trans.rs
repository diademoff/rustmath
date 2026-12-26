//! Transcendental `eval_where` routes:
//! - Case E: Logarithm change-of-base evaluation.
//! - Case F: Trigonometric quadrant & identity evaluation (delegated to `trig`).

#![forbid(unsafe_code)]

#[path = "eval_where_v43_trig.rs"]
mod trig;

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::{as_exact_rat, finalize_expr_solution, flatten_cond};

pub(super) use trig::try_solve_trig;

/// Case E: Log change-of-base (`log_d(c) = v` or `a = log_y(x), b = log_z(x)`).
pub(super) fn try_solve_log(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    if eqs.is_empty() || !guards.is_empty() {
        return Ok(None);
    }
    let mut log_eqs = Vec::with_capacity(eqs.len());
    for eq in &eqs {
        let Some(parsed) = parse_log_eq(eq) else {
            return Ok(None);
        };
        log_eqs.push(parsed);
    }
    let Some(log_vals) = solve_log_basis(&log_eqs)? else {
        return Ok(None);
    };
    let mut changed = false;
    let Some(rewritten) = rewrite_log_target(target, &log_vals, &mut changed, 0)? else {
        return Ok(None);
    };
    if !changed {
        return Ok(None);
    }
    let val = simplify_log_result(&rewritten)?;
    Ok(finalize_expr_solution(
        input,
        MethodId::PowersLogsStandard,
        val,
        None,
    ))
}

struct LogEq {
    arg: BTreeMap<SymbolId, Rat>,
    base: BTreeMap<SymbolId, Rat>,
    rhs: Expr,
}

fn parse_log_eq(eq: &Expr) -> Option<LogEq> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    match_log_side(l, r).or_else(|| match_log_side(r, l))
}

fn match_log_side(side: &Expr, rhs: &Expr) -> Option<LogEq> {
    let Expr::Func(FuncKind::Log, args) = side else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let arg = extract_log_monomial(&args[0], 0)?;
    let base = extract_log_monomial(&args[1], 0)?;
    let mut vars: BTreeSet<SymbolId> = arg.keys().cloned().collect();
    vars.extend(base.keys().cloned());
    if vars.is_empty() || rhs.free_symbols().iter().any(|s| vars.contains(s)) {
        return None;
    }
    Some(LogEq {
        arg,
        base,
        rhs: rhs.clone(),
    })
}

fn extract_log_monomial(expr: &Expr, depth: usize) -> Option<BTreeMap<SymbolId, Rat>> {
    if depth > 32 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(s) => Some(BTreeMap::from([(s.clone(), Rat::one())])),
        Expr::Mul(xs) => {
            let mut acc: BTreeMap<SymbolId, Rat> = BTreeMap::new();
            for x in xs {
                for (k, v) in extract_log_monomial(x, next)? {
                    let cur = acc.entry(k).or_insert_with(Rat::zero);
                    *cur = cur.checked_add(&v).ok()?;
                }
            }
            acc.retain(|_, v| !v.is_zero());
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let er = as_exact_rat(e)?;
            scale_monomial(extract_log_monomial(b, next)?, &er)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            scale_monomial(extract_log_monomial(&args[0], next)?, &half)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = as_exact_rat(&args[0])?;
            if !n.is_integer() || n.numer().to_i64().is_none_or(|d| d < 2) {
                return None;
            }
            let factor = Rat::new(Int::one(), n.numer()).ok()?;
            scale_monomial(extract_log_monomial(&args[1], next)?, &factor)
        }
        _ => None,
    }
}

fn scale_monomial(
    mut map: BTreeMap<SymbolId, Rat>,
    factor: &Rat,
) -> Option<BTreeMap<SymbolId, Rat>> {
    for v in map.values_mut() {
        *v = v.checked_mul(factor).ok()?;
    }
    map.retain(|_, v| !v.is_zero());
    Some(map)
}

fn solve_log_basis(eqs: &[LogEq]) -> Result<Option<BTreeMap<SymbolId, Expr>>, Unsupported> {
    let mut all_vars = BTreeSet::new();
    for eq in eqs {
        all_vars.extend(eq.arg.keys().cloned());
        all_vars.extend(eq.base.keys().cloned());
    }
    if eqs.len() == 1 && all_vars.len() == 2 {
        return solve_single_log_eq(&eqs[0], all_vars);
    }
    for ref_var in &all_vars {
        if let Some(vals) = solve_star_log_eqs(eqs, ref_var, all_vars.len())? {
            return Ok(Some(vals));
        }
    }
    Ok(None)
}

fn solve_single_log_eq(
    eq: &LogEq,
    all_vars: BTreeSet<SymbolId>,
) -> Result<Option<BTreeMap<SymbolId, Expr>>, Unsupported> {
    let mut iter = all_vars.into_iter();
    let (Some(u), Some(w)) = (iter.next(), iter.next()) else {
        return Ok(None);
    };
    let r = eq.arg.get(&u).cloned().unwrap_or_else(Rat::zero);
    let s = eq.arg.get(&w).cloned().unwrap_or_else(Rat::zero);
    let p = eq.base.get(&u).cloned().unwrap_or_else(Rat::zero);
    let q = eq.base.get(&w).cloned().unwrap_or_else(Rat::zero);
    let num = canon(&Expr::add(vec![
        Expr::mul(vec![eq.rhs.clone(), rat_expr(&p)]),
        rat_expr(&r.neg_val()),
    ]))?;
    let den = canon(&Expr::add(vec![
        rat_expr(&s),
        Expr::mul(vec![Expr::int(-1), eq.rhs.clone(), rat_expr(&q)]),
    ]))?;
    if QuadSurd::try_from_expr(&den)?.is_some_and(|z| z.is_zero()) {
        return Ok(None);
    }
    let lw = simplify_log_result(&Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]))?;
    Ok(Some(BTreeMap::from([(u, Expr::int(1)), (w, lw)])))
}

fn solve_star_log_eqs(
    eqs: &[LogEq],
    ref_var: &SymbolId,
    var_count: usize,
) -> Result<Option<BTreeMap<SymbolId, Expr>>, Unsupported> {
    let mut vals = BTreeMap::from([(ref_var.clone(), Expr::int(1))]);
    for eq in eqs {
        if eq.arg.len() != 1 || eq.base.len() != 1 {
            return Ok(None);
        }
        let (Some((ak, av)), Some((bk, bv))) = (eq.arg.iter().next(), eq.base.iter().next()) else {
            return Ok(None);
        };
        if bk == ref_var && ak != ref_var {
            let Ok(sc) = bv.checked_div(av) else {
                return Ok(None);
            };
            vals.insert(
                ak.clone(),
                canon(&Expr::mul(vec![rat_expr(&sc), eq.rhs.clone()]))?,
            );
        } else if ak == ref_var && bk != ref_var {
            let Ok(sc) = av.checked_div(bv) else {
                return Ok(None);
            };
            let inv = Expr::pow(eq.rhs.clone(), Expr::int(-1));
            vals.insert(bk.clone(), canon(&Expr::mul(vec![rat_expr(&sc), inv]))?);
        } else {
            return Ok(None);
        }
    }
    Ok((vals.len() == var_count).then_some(vals))
}

fn rewrite_log_target(
    expr: &Expr,
    log_vals: &BTreeMap<SymbolId, Expr>,
    changed: &mut bool,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    if depth > 48 {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let (Some(am), Some(bm)) = (
                extract_log_monomial(&args[0], 0),
                extract_log_monomial(&args[1], 0),
            ) else {
                return Ok(None);
            };
            let (Some(num), Some(den)) = (
                eval_log_combo(&am, log_vals)?,
                eval_log_combo(&bm, log_vals)?,
            ) else {
                return Ok(None);
            };
            if QuadSurd::try_from_expr(&den)?.is_some_and(|z| z.is_zero()) {
                return Ok(None);
            }
            *changed = true;
            let raw = Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]);
            Ok(Some(simplify_log_result(&raw)?))
        }
        Expr::Add(xs) => rewrite_log_list(xs, log_vals, changed, next, Expr::add),
        Expr::Mul(xs) => rewrite_log_list(xs, log_vals, changed, next, Expr::mul),
        Expr::Pow(b, e) => {
            let (Some(nb), Some(ne)) = (
                rewrite_log_target(b, log_vals, changed, next)?,
                rewrite_log_target(e, log_vals, changed, next)?,
            ) else {
                return Ok(None);
            };
            Ok(Some(Expr::pow(nb, ne)))
        }
        other => Ok(Some(other.clone())),
    }
}

fn rewrite_log_list(
    xs: &[Expr],
    log_vals: &BTreeMap<SymbolId, Expr>,
    changed: &mut bool,
    next: usize,
    build: fn(Vec<Expr>) -> Expr,
) -> Result<Option<Expr>, Unsupported> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let Some(nx) = rewrite_log_target(x, log_vals, changed, next)? else {
            return Ok(None);
        };
        out.push(nx);
    }
    Ok(Some(build(out)))
}

fn eval_log_combo(
    mono: &BTreeMap<SymbolId, Rat>,
    log_vals: &BTreeMap<SymbolId, Expr>,
) -> Result<Option<Expr>, Unsupported> {
    let mut terms = Vec::with_capacity(mono.len());
    for (k, e) in mono {
        let Some(v) = log_vals.get(k) else {
            return Ok(None);
        };
        terms.push(Expr::mul(vec![rat_expr(e), v.clone()]));
    }
    Ok(Some(if terms.is_empty() {
        Expr::int(0)
    } else {
        canon(&Expr::add(terms))?
    }))
}

fn simplify_log_result(expr: &Expr) -> Result<Expr, Unsupported> {
    let c = canon(expr)?;
    if c.free_symbols().is_empty()
        && let Some(s) = QuadSurd::try_from_expr(&c)?
    {
        return Ok(s.to_expr());
    }
    Ok(c)
}
