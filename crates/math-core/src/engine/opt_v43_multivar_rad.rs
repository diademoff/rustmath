//! Structured radical-sum multivariable solvers for `opt_v43`:
//! Minkowski log-trig radical sums and zero-product 3-radical sums.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check_substitute, trig_v43_interval_verify};

use super::super::eval_point::substitute_many;
use super::helpers::{const_rat, eval_clean, poly_const, poly_lin_coeff, rat_to_expr};
use super::parse::{MultivarOpt, OptBounds, OptDomain, OptKind, UnivarOpt, flip_rel};
use super::parse_mv::encode_mv_result;
use super::univar::solve_rational_opt;

/// Dispatches Minkowski log-trig and zero-product 3-radical solvers.
pub(super) fn solve_multivar_rad(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    solve_minkowski_log_trig(mv).or_else(|| solve_zero_prod_radicals(mv))
}

/// Solves 3-term log-trig Minkowski sum and builds exact witness `(a*, x*)`.
fn solve_minkowski_log_trig(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if !mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() || !mv.ineqs.is_empty() {
        return None;
    }
    let Expr::Add(xs) = &mv.obj else {
        return None;
    };
    let [
        Expr::Func(FuncKind::Sqrt, r1),
        Expr::Func(FuncKind::Sqrt, r2),
        Expr::Func(FuncKind::Sqrt, r3),
    ] = xs.as_slice()
    else {
        return None;
    };
    let ([e1], [e2], [e3]) = (r1.as_slice(), r2.as_slice(), r3.as_slice()) else {
        return None;
    };
    let (a1, b1) = extract_log_trig_sq(e1, FuncKind::Cos)?;
    let (a2, b2) = extract_log_trig_sq(e2, FuncKind::Sin)?;
    let (a3, b3) = extract_log_trig_sq(e3, FuncKind::Tan)?;
    let sx = a1.checked_sub(&a2).ok()?.checked_add(&a3).ok()?;
    let sy = b1.checked_add(&b2).ok()?.checked_add(&b3).ok()?;
    let sq = sx
        .checked_mul(&sx)
        .ok()?
        .checked_add(&sy.checked_mul(&sy).ok()?)
        .ok()?;
    let val = eval_clean(&Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&sq)]));
    let ratio = sx.checked_div(&sy).ok()?;
    let u = ratio.checked_mul(&b1).ok()?.checked_sub(&a1).ok()?;
    let v = ratio
        .checked_mul(&b2)
        .ok()?
        .checked_add(&a2)
        .ok()?
        .neg_val();
    let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?;
    if u != neg_half || v != neg_half {
        return None;
    }
    let pi_over_8 = trig_v43_interval_verify::pi_mul(Rat::new(Int::one(), Int::from_i64(8)).ok()?);
    let mut env = BTreeMap::new();
    env.insert(mv.vars[0].clone(), Expr::int(2));
    env.insert(mv.vars[1].clone(), eval_clean(&pi_over_8));
    encode_mv_result(mv, val, &env, Vec::new())
}

fn extract_log_trig_sq(expr: &Expr, kind: FuncKind) -> Option<(Rat, Rat)> {
    let mut terms = Vec::new();
    collect_adds(expr, &mut terms);
    let (mut c0, mut c1, mut c2) = (Rat::zero(), Rat::zero(), Rat::zero());
    for t in terms {
        if let Some(r) = const_rat(t) {
            c0 = c0.checked_add(&r).ok()?;
        } else if let Some(k) = log_trig_pow_coeff(t, kind) {
            c1 = c1.checked_add(&k).ok()?;
        } else if is_sq_log_trig(t, kind) {
            c2 = c2.checked_add(&Rat::one()).ok()?;
        } else {
            return None;
        }
    }
    if c2 != Rat::one() {
        return None;
    }
    let a = c1.checked_div(&Rat::from_i64(2)).ok()?;
    let b = c0
        .checked_sub(&a.checked_mul(&a).ok()?)
        .ok()?
        .checked_exact_sqrt()
        .ok()??;
    b.is_positive().then_some((a, b))
}

fn is_sq_log_trig(expr: &Expr, kind: FuncKind) -> bool {
    let Expr::Pow(base, exp) = expr else {
        return false;
    };
    const_rat(exp) == Some(Rat::from_i64(2))
        && matches!(base.as_ref(), Expr::Func(FuncKind::Log, args) if args.len() == 2
            && matches!(&args[0], Expr::Func(k, u) if *k == kind && u.len() == 1))
}

fn log_trig_pow_coeff(expr: &Expr, kind: FuncKind) -> Option<Rat> {
    if let Expr::Mul(xs) = expr
        && xs.len() == 2
        && let Some(r) = const_rat(&xs[0])
    {
        return r.checked_mul(&log_trig_pow_coeff(&xs[1], kind)?).ok();
    }
    let Expr::Func(FuncKind::Log, args) = expr else {
        return None;
    };
    let [arg, _] = args.as_slice() else {
        return None;
    };
    match arg {
        Expr::Pow(inner, exp) if matches!(inner.as_ref(), Expr::Func(k, u) if *k == kind && u.len() == 1) => {
            const_rat(exp)
        }
        Expr::Func(k, u) if *k == kind && u.len() == 1 => Some(Rat::one()),
        _ => None,
    }
}

fn collect_adds<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| collect_adds(x, out)),
        other => out.push(other),
    }
}

/// Solves 3-radical sum `sqrt(R1) + sqrt(R2) + sqrt(R3)` over box where `R1*R2*R3 = -(A*B*C)^2`.
fn solve_zero_prod_radicals(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() {
        return None;
    }
    let Expr::Add(xs) = &mv.obj else {
        return None;
    };
    let [
        Expr::Func(FuncKind::Sqrt, a1),
        Expr::Func(FuncKind::Sqrt, a2),
        Expr::Func(FuncKind::Sqrt, a3),
    ] = xs.as_slice()
    else {
        return None;
    };
    let ([r1], [r2], [r3]) = (a1.as_slice(), a2.as_slice(), a3.as_slice()) else {
        return None;
    };
    let box_b = extract_box_bounds(mv)?;
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let mut best: Option<(Expr, BTreeMap<SymbolId, Expr>)> = None;
    for r in [r1, r2, r3] {
        let Expr::Mul(ms) = r else {
            return None;
        };
        for m in ms {
            if let Some((cand_v, cand_env)) = solve_line_in_box(mv, m, x, y, &box_b) {
                let better = best.as_ref().is_none_or(|(bv, _)| {
                    trig_v43_interval_verify::cmp_const_real(&cand_v, bv) == Some(Ordering::Greater)
                });
                if better {
                    best = Some((cand_v, cand_env));
                }
            }
        }
    }
    let (val, env) = best?;
    encode_mv_result(mv, val, &env, Vec::new())
}

type LineParam = (SymbolId, Expr, SymbolId, Rat, Rat);

fn parameterize_box_line(
    lin: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    (xl, xh, yl, yh): &(Rat, Rat, Rat, Rat),
) -> Option<LineParam> {
    let p = MultiPoly::from_expr(lin).ok()??;
    if !p.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
        return None;
    }
    let (a, b, c) = (poly_lin_coeff(&p, x), poly_lin_coeff(&p, y), poly_const(&p));
    if b.is_zero() && !a.is_zero() {
        let x0 = c.neg_val().checked_div(&a).ok()?;
        return (x0 >= *xl && x0 <= *xh).then(|| {
            (
                x.clone(),
                rat_to_expr(&x0),
                y.clone(),
                yl.clone(),
                yh.clone(),
            )
        });
    }
    if a.is_zero() && !b.is_zero() {
        let y0 = c.neg_val().checked_div(&b).ok()?;
        return (y0 >= *yl && y0 <= *yh).then(|| {
            (
                y.clone(),
                rat_to_expr(&y0),
                x.clone(),
                xl.clone(),
                xh.clone(),
            )
        });
    }
    if a.is_zero() || b.is_zero() {
        return None;
    }
    let (sl, ic) = (
        a.neg_val().checked_div(&b).ok()?,
        c.neg_val().checked_div(&b).ok()?,
    );
    let r = Expr::add(vec![
        Expr::mul(vec![rat_to_expr(&sl), Expr::Symbol(x.clone())]),
        rat_to_expr(&ic),
    ]);
    let t1 = yl.checked_sub(&ic).ok()?.checked_div(&sl).ok()?;
    let t2 = yh.checked_sub(&ic).ok()?.checked_div(&sl).ok()?;
    let (lx, hx) = (
        xl.clone().max(t1.clone().min(t2.clone())),
        xh.clone().min(t1.max(t2)),
    );
    (lx < hx).then(|| (y.clone(), r, x.clone(), lx, hx))
}

fn solve_line_in_box(
    mv: &MultivarOpt,
    lin: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    box_b: &(Rat, Rat, Rat, Rat),
) -> Option<(Expr, BTreeMap<SymbolId, Expr>)> {
    let (elim, repl, free_v, lo, hi) = parameterize_box_line(lin, x, y, box_b)?;
    let Expr::Add(terms) = domain_check_substitute(&mv.obj, &elim, &repl) else {
        return None;
    };
    let rad = terms.iter().find_map(|t| {
        let Expr::Func(FuncKind::Sqrt, args) = t else {
            return None;
        };
        let q = UniPoly::from_expr(args.first()?, &free_v).ok()??;
        (!q.is_zero()).then(|| args[0].clone())
    })?;
    let opt = UnivarOpt {
        kind: OptKind::Max,
        var: free_v.clone(),
        domain: OptDomain::Interval(OptBounds {
            lo: Some((rat_to_expr(&lo), true)),
            hi: Some((rat_to_expr(&hi), true)),
        }),
        obj: rad,
    };
    let solved = solve_rational_opt(&opt)?;
    if const_rat(&solved.val).is_none_or(|r| r.is_negative()) {
        return None;
    }
    let mut env = BTreeMap::new();
    env.insert(free_v, solved.pts.first()?.clone());
    env.insert(elim, eval_clean(&substitute_many(&repl, &env)));
    Some((
        eval_clean(&Expr::func(FuncKind::Sqrt, vec![solved.val])),
        env,
    ))
}

fn extract_box_bounds(mv: &MultivarOpt) -> Option<(Rat, Rat, Rat, Rat)> {
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let (mut xl, mut xh, mut yl, mut yh) = (None, None, None, None);
    for r in &mv.ineqs {
        let Expr::Rel(op, l, rhs) = r else {
            return None;
        };
        let (v, val, eff) = match (l.as_ref(), rhs.as_ref()) {
            (Expr::Symbol(s), c) => (s, const_rat(c)?, *op),
            (c, Expr::Symbol(s)) => (s, const_rat(c)?, flip_rel(*op)),
            _ => return None,
        };
        let (lo, hi) = if v == x {
            (&mut xl, &mut xh)
        } else if v == y {
            (&mut yl, &mut yh)
        } else {
            return None;
        };
        match eff {
            RelOp::Ge => *lo = Some(val),
            RelOp::Le => *hi = Some(val),
            _ => return None,
        }
    }
    let (xl, xh, yl, yh) = (xl?, xh?, yl?, yh?);
    (xl < xh && yl < yh).then_some((xl, xh, yl, yh))
}
