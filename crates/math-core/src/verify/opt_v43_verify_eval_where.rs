//! Independent TCB verifier for `eval_where(opt_*, cond)` optimization wrappers:
//! function-definition substitution, Vieta quadratic root-square extrema, and
//! symmetric-system extrema.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::{domain_check, eval};
use super::elim_cert::feasible_interval_from_le;
use super::parse::{OptDomain, OptKind, UnivarOpt, parse_univar_opt};

/// Verifies `eval_where(opt_expr, cond)` wrappers (func-def, Vieta, symmetric system).
pub(super) fn verify_eval_where_opt(
    target: &Expr,
    cond: &Expr,
    claimed: &Expr,
    step_args: &[Expr],
) -> bool {
    verify_func_def_opt(target, cond, claimed, step_args)
        || verify_vieta_opt(target, cond, claimed, step_args)
        || verify_sym_sys_opt(target, cond, claimed, step_args)
}

/// Verifies `eval_where(opt_*(p, P(1)/P(0)), P*(x) = body)`.
fn verify_func_def_opt(target: &Expr, cond: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = cond else {
        return false;
    };
    let (fname, param) = match lhs.as_ref() {
        Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Symbol(f), Expr::Symbol(p)) => (f, p),
            _ => return false,
        },
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 => match &args[0] {
            Expr::Symbol(p) => (name, p),
            _ => return false,
        },
        _ => return false,
    };
    let Some(mut opt) = parse_univar_opt(target) else {
        return false;
    };
    let Some(expanded) = expand_mul_func(&opt.obj, fname, param, rhs) else {
        return false;
    };
    if expanded.free_symbols().contains(fname) {
        return false;
    }
    opt.obj = expanded;
    let Some(w) = step_args.first() else {
        return false;
    };
    if opt.kind.is_arg() {
        super::verify_univar_any(&opt, w, claimed, Some(core::slice::from_ref(claimed)))
    } else {
        super::verify_univar_any(&opt, claimed, w, None)
    }
}

fn expand_mul_func(expr: &Expr, fname: &SymbolId, param: &SymbolId, body: &Expr) -> Option<Expr> {
    match expr {
        Expr::Mul(xs) if xs.len() == 2 && xs[0] == Expr::Symbol(fname.clone()) => {
            Some(domain_check::substitute_expr(body, param, &xs[1]))
        }
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name == fname && args.len() == 1 => {
            Some(domain_check::substitute_expr(body, param, &args[0]))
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

/// Verifies Vieta root-square-sum optimization under `x^2 + b(a)x + c(a) = 0` or `{x_1+x_2=S, x_1*x_2=P}`.
fn verify_vieta_opt(target: &Expr, cond: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Some((s_expr, p_expr, param)) = parse_vieta_cond(cond) else {
        return false;
    };
    let disc = Expr::add(vec![
        Expr::pow(s_expr.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), p_expr.clone()]),
    ]);
    let Some(bounds) = feasible_interval_from_le(&Expr::int(0), &disc, &param) else {
        return false;
    };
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
        return false;
    };
    let Expr::FuncCall {
        name: cn,
        order: 0,
        args: c_args,
    } = claimed
    else {
        return false;
    };
    if name.as_str() != "tuple_expr"
        || cn.as_str() != "tuple_expr"
        || t_args.len() != c_args.len()
        || step_args.len() != t_args.len()
    {
        return false;
    }
    t_args
        .iter()
        .zip(c_args)
        .zip(step_args)
        .all(|((sub_t, sub_c), sub_w)| {
            verify_vieta_component(sub_t, sub_c, sub_w, &param, &bounds, &sq_sum)
        })
}

fn verify_vieta_component(
    sub_t: &Expr,
    sub_c: &Expr,
    sub_w: &Expr,
    param: &SymbolId,
    bounds: &super::parse::OptBounds,
    sq_sum: &Expr,
) -> bool {
    let Some(mut opt) = parse_univar_opt(sub_t) else {
        return false;
    };
    if opt.var != *param {
        return false;
    }
    let expected_obj = Expr::add(vec![
        Expr::pow(Expr::Symbol(SymbolId::new("x_1")), Expr::int(2)),
        Expr::pow(Expr::Symbol(SymbolId::new("x_2")), Expr::int(2)),
    ]);
    if !eval::eval_diff_is_zero(&opt.obj, &expected_obj) {
        return false;
    }
    opt.domain = OptDomain::Interval(bounds.clone());
    opt.obj = sq_sum.clone();
    if opt.kind.is_arg() {
        let pts = match sub_c {
            Expr::FuncCall {
                name,
                order: 0,
                args,
            } if name.as_str() == "tuple_expr" && !args.is_empty() => args.clone(),
            single => vec![single.clone()],
        };
        super::verify_univar_any(&opt, sub_w, &pts[0], Some(&pts))
    } else {
        super::verify_univar_any(&opt, sub_c, sub_w, None)
    }
}

fn parse_vieta_cond(cond: &Expr) -> Option<(Expr, Expr, SymbolId)> {
    if let Expr::Rel(RelOp::Eq, l, r) = cond
        && **r == Expr::int(0)
    {
        let p = MultiPoly::from_expr(l).ok()??;
        let x = SymbolId::new("x");
        let syms: Vec<SymbolId> = l.free_symbols().into_iter().filter(|s| s != &x).collect();
        if syms.len() != 1 {
            return None;
        }
        let (a, b, c) = extract_quad_in_x(&p, &x)?;
        if a != Rat::one() {
            return None;
        }
        return Some((Expr::mul(vec![Expr::int(-1), b]), c, syms[0].clone()));
    }
    let Expr::System(rows) = cond else {
        return None;
    };
    let (mut s_expr, mut p_expr) = (None, None);
    let (x1, x2) = (SymbolId::new("x_1"), SymbolId::new("x_2"));
    let sum_e = Expr::add(vec![Expr::Symbol(x1.clone()), Expr::Symbol(x2.clone())]);
    let prod_e = Expr::mul(vec![Expr::Symbol(x1), Expr::Symbol(x2)]);
    for row in rows {
        if let Expr::Rel(RelOp::Eq, l, r) = row {
            if eval::eval_diff_is_zero(l, &sum_e) {
                s_expr = Some(r.as_ref().clone());
            } else if eval::eval_diff_is_zero(l, &prod_e) {
                p_expr = Some(r.as_ref().clone());
            }
        }
    }
    let (s, p) = (s_expr?, p_expr?);
    let mut syms = s.free_symbols();
    syms.extend(p.free_symbols());
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    Some((s, p, param))
}

fn extract_quad_in_x(p: &MultiPoly, x: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    let mut a = Rat::zero();
    let (mut bt, mut ct) = (BTreeMap::new(), BTreeMap::new());
    for (m, coeff) in p.terms() {
        let dx = m.get(x).copied().unwrap_or(0);
        if dx > 2 {
            return None;
        }
        let mut rest = m.clone();
        rest.remove(x);
        match dx {
            2 if rest.is_empty() => a = a.checked_add(coeff).ok()?,
            2 => return None,
            1 => {
                bt.insert(rest, coeff.clone());
            }
            _ => {
                ct.insert(rest, coeff.clone());
            }
        }
    }
    Some((
        a,
        MultiPoly::from_terms(bt).ok()?.to_expr(),
        MultiPoly::from_terms(ct).ok()?.to_expr(),
    ))
}

/// Verifies symmetric-system optimization `eval_where(opt_max(z, x^2+y^2), {x-y=d(z), xy=p(z)})`.
fn verify_sym_sys_opt(target: &Expr, cond: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Some((kind, z, d_expr, p_expr)) = parse_sym_sys_opt(target, cond) else {
        return false;
    };
    let disc = Expr::add(vec![
        Expr::pow(d_expr.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(4), p_expr.clone()]),
    ]);
    let (Some(bounds), Some(w)) = (
        feasible_interval_from_le(&Expr::int(0), &disc, &z),
        step_args.first(),
    ) else {
        return false;
    };
    let reduced = Expr::add(vec![
        Expr::pow(d_expr, Expr::int(2)),
        Expr::mul(vec![Expr::int(2), p_expr]),
    ]);
    let opt = UnivarOpt {
        kind,
        var: z,
        domain: OptDomain::Interval(bounds),
        obj: reduced,
    };
    super::verify_univar_any(&opt, claimed, w, None)
}

fn parse_sym_sys_opt(target: &Expr, cond: &Expr) -> Option<(OptKind, SymbolId, Expr, Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str()).filter(|k| !k.is_arg())?;
    let [Expr::Symbol(z), obj] = args.as_slice() else {
        return None;
    };
    let Expr::System(rows) = cond else {
        return None;
    };
    let [eq1, eq2] = rows.as_slice() else {
        return None;
    };
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let diff_xy = Expr::add(vec![
        Expr::Symbol(x.clone()),
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(y.clone())]),
    ]);
    let prod_xy = Expr::mul(vec![Expr::Symbol(x.clone()), Expr::Symbol(y.clone())]);
    let sq_sum = Expr::add(vec![
        Expr::pow(Expr::Symbol(x.clone()), Expr::int(2)),
        Expr::pow(Expr::Symbol(y.clone()), Expr::int(2)),
    ]);
    if !eval::eval_diff_is_zero(obj, &sq_sum) {
        return None;
    }
    let d_expr = solve_for_subexpr(eq1, &diff_xy, &x, &y)?;
    let p_expr = solve_for_subexpr(eq2, &prod_xy, &x, &y)?;
    Some((kind, z.clone(), d_expr, p_expr))
}

fn solve_for_subexpr(eq: &Expr, sub: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let res = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    for sign in [1i64, -1i64] {
        let cand = Expr::add(vec![
            Expr::mul(vec![Expr::int(-sign), res.clone()]),
            sub.clone(),
        ]);
        let syms = cand.free_symbols();
        if !syms.contains(x) && !syms.contains(y) {
            let check = Expr::add(vec![
                sub.clone(),
                Expr::mul(vec![Expr::int(-1), cand.clone()]),
            ]);
            if eval::eval_diff_is_zero(&res, &Expr::mul(vec![Expr::int(sign), check])) {
                return Some(cand);
            }
        }
    }
    None
}
