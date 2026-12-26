//! `eval_where(opt_*, cond)` solvers for `opt_v43`:
//! function-definition substitution, Vieta root-square extrema, and symmetric systems.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::domain_check_substitute;

use super::elim::feasible_quad_interval;
use super::parse::{OptDomain, OptKind, UnivarOpt, parse_univar_opt};
use super::univar::solve_univar;

/// Solves `eval_where(opt_*, cond)` wrappers (func-def, Vieta, symmetric systems).
pub(super) fn solve_eval_where_opt(target: &Expr, cond: &Expr) -> Option<(Expr, Vec<Expr>)> {
    solve_func_def_opt(target, cond)
        .or_else(|| solve_vieta_opt(target, cond))
        .or_else(|| solve_sym_sys_opt(target, cond))
}

fn solve_func_def_opt(target: &Expr, cond: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = cond else {
        return None;
    };
    let (fname, param) = match lhs.as_ref() {
        Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Symbol(f), Expr::Symbol(p)) => (f, p),
            _ => return None,
        },
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 => match &args[0] {
            Expr::Symbol(p) => (name, p),
            _ => return None,
        },
        _ => return None,
    };
    let mut opt = parse_univar_opt(target)?;
    opt.obj = expand_mul_func(&opt.obj, fname, param, rhs)?;
    if opt.obj.free_symbols().contains(fname) {
        return None;
    }
    let solved = solve_univar(&opt)?;
    if opt.kind.is_arg() {
        (solved.pts.len() == 1).then(|| (solved.pts[0].clone(), vec![solved.val]))
    } else {
        Some((solved.val, vec![solved.pts.first()?.clone()]))
    }
}

fn expand_mul_func(expr: &Expr, fname: &SymbolId, param: &SymbolId, body: &Expr) -> Option<Expr> {
    match expr {
        Expr::Mul(xs) if xs.len() == 2 && xs[0] == Expr::Symbol(fname.clone()) => {
            Some(domain_check_substitute(body, param, &xs[1]))
        }
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name == fname && args.len() == 1 => {
            Some(domain_check_substitute(body, param, &args[0]))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| expand_mul_func(x, fname, param, body))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| expand_mul_func(x, fname, param, body))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            expand_mul_func(b, fname, param, body)?,
            expand_mul_func(e, fname, param, body)?,
        )),
        other => Some(other.clone()),
    }
}

fn solve_vieta_opt(target: &Expr, cond: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let (s_expr, p_expr, param) = parse_vieta_cond(cond)?;
    let disc = Expr::add(vec![
        Expr::pow(s_expr.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), p_expr.clone()]),
    ]);
    let bounds = feasible_quad_interval(&Expr::int(0), &disc, &param)?;
    let sq_sum = Expr::add(vec![
        Expr::pow(s_expr, Expr::int(2)),
        Expr::mul(vec![Expr::int(-2), p_expr]),
    ]);
    let Expr::FuncCall {
        name,
        order: 0,
        args: t_args,
    } = target
    else {
        return None;
    };
    if name.as_str() != "tuple_expr" || t_args.is_empty() {
        return None;
    }
    let (mut vals, mut ws) = (Vec::new(), Vec::new());
    for sub_t in t_args {
        let mut opt = parse_univar_opt(sub_t)?;
        if opt.var != param {
            return None;
        }
        opt.domain = OptDomain::Interval(bounds.clone());
        opt.obj = sq_sum.clone();
        let solved = solve_univar(&opt)?;
        if opt.kind.is_arg() {
            let claimed = if solved.pts.len() == 1 {
                solved.pts[0].clone()
            } else {
                Expr::func_call(SymbolId::new("tuple_expr"), 0, solved.pts)
            };
            vals.push(claimed);
            ws.push(solved.val);
        } else {
            vals.push(solved.val);
            ws.push(solved.pts.first()?.clone());
        }
    }
    Some((Expr::func_call(SymbolId::new("tuple_expr"), 0, vals), ws))
}

fn parse_vieta_cond(cond: &Expr) -> Option<(Expr, Expr, SymbolId)> {
    if let Expr::Rel(RelOp::Eq, l, r) = cond
        && **r == Expr::int(0)
    {
        return parse_vieta_quad_eq(l);
    }
    let Expr::System(rows) = cond else {
        return None;
    };
    let (x1, x2) = (SymbolId::new("x_1"), SymbolId::new("x_2"));
    let sum_p = MultiPoly::var(x1.clone())
        .checked_add(&MultiPoly::var(x2.clone()))
        .ok()?;
    let prod_p = MultiPoly::var(x1).checked_mul(&MultiPoly::var(x2)).ok()?;
    let (mut s_e, mut p_e) = (None, None);
    for row in rows {
        if let Expr::Rel(RelOp::Eq, l, r) = row
            && let Ok(Some(lp)) = MultiPoly::from_expr(l)
        {
            if lp == sum_p {
                s_e = Some(r.as_ref().clone());
            } else if lp == prod_p {
                p_e = Some(r.as_ref().clone());
            }
        }
    }
    let (s, p) = (s_e?, p_e?);
    let mut syms = s.free_symbols();
    syms.extend(p.free_symbols());
    (syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()
        .map(|param| (s, p, param))
}

fn parse_vieta_quad_eq(lhs: &Expr) -> Option<(Expr, Expr, SymbolId)> {
    let p = MultiPoly::from_expr(lhs).ok()??;
    let x = SymbolId::new("x");
    let syms: Vec<SymbolId> = lhs.free_symbols().into_iter().filter(|s| s != &x).collect();
    if syms.len() != 1 {
        return None;
    }
    let (mut a, mut bt, mut ct) = (Rat::zero(), BTreeMap::new(), BTreeMap::new());
    for (m, c) in p.terms() {
        let dx = m.get(&x).copied().unwrap_or(0);
        if dx > 2 {
            return None;
        }
        let mut rest = m.clone();
        rest.remove(&x);
        match dx {
            2 if rest.is_empty() => a = a.checked_add(c).ok()?,
            2 => return None,
            1 => {
                bt.insert(rest, c.clone());
            }
            _ => {
                ct.insert(rest, c.clone());
            }
        }
    }
    if a != Rat::one() {
        return None;
    }
    let b = MultiPoly::from_terms(bt).ok()?.to_expr();
    let c = MultiPoly::from_terms(ct).ok()?.to_expr();
    Some((Expr::mul(vec![Expr::int(-1), b]), c, syms[0].clone()))
}

fn solve_sym_sys_opt(target: &Expr, cond: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str()).filter(|k| !k.is_arg())?;
    let [Expr::Symbol(z), _] = args.as_slice() else {
        return None;
    };
    let Expr::System(rows) = cond else {
        return None;
    };
    let [eq1, eq2] = rows.as_slice() else {
        return None;
    };
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let diff_p = MultiPoly::var(x.clone())
        .checked_sub(&MultiPoly::var(y.clone()))
        .ok()?;
    let prod_p = MultiPoly::var(x.clone())
        .checked_mul(&MultiPoly::var(y.clone()))
        .ok()?;
    let d_expr = extract_poly_sub(eq1, &diff_p, &x, &y)?;
    let p_expr = extract_poly_sub(eq2, &prod_p, &x, &y)?;
    let disc = Expr::add(vec![
        Expr::pow(d_expr.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(4), p_expr.clone()]),
    ]);
    let bounds = feasible_quad_interval(&Expr::int(0), &disc, z)?;
    let obj = Expr::add(vec![
        Expr::pow(d_expr, Expr::int(2)),
        Expr::mul(vec![Expr::int(2), p_expr]),
    ]);
    let solved = solve_univar(&UnivarOpt {
        kind,
        var: z.clone(),
        domain: OptDomain::Interval(bounds),
        obj,
    })?;
    Some((solved.val, vec![solved.pts.first()?.clone()]))
}

fn extract_poly_sub(eq: &Expr, target: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let res = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let cand = target.checked_sub(&res.checked_scale(&sign).ok()?).ok()?;
        let expr = cand.to_expr();
        let syms = expr.free_symbols();
        if !syms.contains(x) && !syms.contains(y) {
            return Some(expr);
        }
    }
    None
}
