//! Extremum-lock Diophantine linear-angle reduction and zero-product /
//! radical branching routes for multivariable trigonometric systems.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::alg_eq::difference;
use super::super::m3_trig_eq_forms::{flatten_add, linear_argument, split_coefficient};
use super::ext::{
    TrigOutcome, Tuple, UnivarSol, eval_f64, fresh_params, pi_expr, pi_multiple, sub_var,
};
use super::univar::solve_univar_trig_eq;

type ExtremumTerm = (Rat, FuncKind, Expr);

/// Solves `c1*f1(u(x)) + c2*f2(v(y)) = R` when `|R| >= |c1| + |c2|` together
/// with a linear angle relation `a*x + b*y = c`.
pub(super) fn try_extremum_lock_linear(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Expr,
    pk: &SymbolId,
) -> Option<Vec<Tuple>> {
    let ((c1, k1, arg1), (c2, k2, arg2), rhs_r) = parse_two_bounded_terms(eq, x, y)?;
    let max_amp = c1.abs().checked_add(&c2.abs()).ok()?;
    if rhs_r.abs() > max_amp {
        return Some(Vec::new());
    }
    if rhs_r.abs() != max_amp || rhs_r.is_zero() {
        return None;
    }
    let s1 = if rhs_r.is_positive() == c1.is_positive() {
        1
    } else {
        -1
    };
    let s2 = if rhs_r.is_positive() == c2.is_positive() {
        1
    } else {
        -1
    };
    let (x0, px) = solve_extremum_pi(k1, s1, &arg1, x)?;
    let (y0, py) = solve_extremum_pi(k2, s2, &arg2, y)?;
    let c_pi = pi_multiple(c)?;
    build_diophantine_tuple(x, y, a, b, &c_pi, &x0, &px, &y0, &py, pk)
}

#[allow(clippy::too_many_arguments)]
fn build_diophantine_tuple(
    x: &SymbolId,
    y: &SymbolId,
    a: &Rat,
    b: &Rat,
    c_pi: &Rat,
    x0: &Rat,
    px: &Rat,
    y0: &Rat,
    py: &Rat,
    pk: &SymbolId,
) -> Option<Vec<Tuple>> {
    let offset = a
        .checked_mul(x0)
        .ok()?
        .checked_add(&b.checked_mul(y0).ok()?)
        .ok()?;
    let rhs_d = c_pi.checked_sub(&offset).ok()?;
    let (ap, bp) = (a.checked_mul(px).ok()?, b.checked_mul(py).ok()?);
    let Some((k0, ks, m0, ms)) = solve_diophantine_rat(&ap, &bp, &rhs_d) else {
        return Some(Vec::new());
    };
    let xb = x0
        .checked_add(&px.checked_mul(&Rat::from_i64(k0)).ok()?)
        .ok()?;
    let xp = px.checked_mul(&Rat::from_i64(ks)).ok()?;
    let yb = y0
        .checked_add(&py.checked_mul(&Rat::from_i64(m0)).ok()?)
        .ok()?;
    let yp = py.checked_mul(&Rat::from_i64(ms)).ok()?;
    let xv = canon(&Expr::add(vec![
        pi_expr(&xb),
        Expr::mul(vec![pi_expr(&xp), Expr::Symbol(pk.clone())]),
    ]))
    .ok()?;
    let yv = canon(&Expr::add(vec![
        pi_expr(&yb),
        Expr::mul(vec![pi_expr(&yp), Expr::Symbol(pk.clone())]),
    ]))
    .ok()?;
    let mut t = BTreeMap::new();
    t.insert(x.clone(), xv);
    t.insert(y.clone(), yv);
    Some(vec![t])
}

fn parse_two_bounded_terms(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(ExtremumTerm, ExtremumTerm, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = canon_expand(&difference(l, r)).ok()?;
    let (mut t1, mut t2, mut const_v) = (None, None, QuadSurd::from_rat(&Rat::zero()));
    for term in flatten_add(&diff) {
        if term.free_symbols().is_empty() {
            const_v = const_v
                .checked_add(&QuadSurd::try_from_expr(&term).ok()??)
                .ok()?;
            continue;
        }
        let (coeff, core) = split_coefficient(&term);
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) = core else {
            return None;
        };
        let [arg] = args.as_slice() else { return None };
        if !coeff.b().is_zero() {
            return None;
        }
        let syms = arg.free_symbols();
        let slot = if syms.contains(x) && !syms.contains(y) && t1.is_none() {
            &mut t1
        } else if syms.contains(y) && !syms.contains(x) && t2.is_none() {
            &mut t2
        } else {
            return None;
        };
        *slot = Some((coeff.a().clone(), k, arg.clone()));
    }
    let rhs = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&const_v)
        .ok()?;
    rhs.b()
        .is_zero()
        .then(|| (t1, t2, rhs.a().clone()))
        .and_then(|(a, b, r)| Some((a?, b?, r)))
}

fn solve_extremum_pi(kind: FuncKind, sign: i64, arg: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (k, b_expr) = linear_argument(arg, var)?;
    let b_pi = pi_multiple(&b_expr)?;
    let angle = match (kind, sign) {
        (FuncKind::Sin, 1) => Rat::new(Int::one(), Int::from_i64(2)).ok()?,
        (FuncKind::Sin, _) => Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?,
        (FuncKind::Cos, 1) => Rat::zero(),
        _ => Rat::one(),
    };
    let base = angle.checked_sub(&b_pi).ok()?.checked_div(&k).ok()?;
    let period = Rat::from_i64(2).checked_div(&k.abs()).ok()?;
    Some((base, period))
}

fn solve_diophantine_rat(p: &Rat, q: &Rat, r: &Rat) -> Option<(i64, i64, i64, i64)> {
    let d = p
        .denom()
        .to_i64()?
        .checked_mul(q.denom().to_i64()?)?
        .checked_mul(r.denom().to_i64()?)?;
    let pi = p.checked_mul(&Rat::from_i64(d)).ok()?.numer().to_i64()?;
    let qi = q.checked_mul(&Rat::from_i64(d)).ok()?.numer().to_i64()?;
    let ri = r.checked_mul(&Rat::from_i64(d)).ok()?.numer().to_i64()?;
    let (g, u0, v0) = egcd(pi, qi);
    if g == 0 || ri % g != 0 {
        return None;
    }
    let scale = ri / g;
    let (k0, m0) = (u0.checked_mul(scale)?, v0.checked_mul(scale)?);
    Some((k0, qi / g, m0, -(pi / g)))
}

fn egcd(a: i64, b: i64) -> (i64, i64, i64) {
    if b == 0 {
        (a.abs(), if a < 0 { -1 } else { 1 }, 0)
    } else {
        let (g, x, y) = egcd(b, a % b);
        (g, y, x - (a / b) * y)
    }
}

// ---- Route 3: Product-with-radical / zero-product branching ------------

pub(super) fn try_zero_product_branch(
    eqs: &[Expr],
    vars: &[SymbolId],
    prob: &Expr,
) -> Option<TrigOutcome> {
    if eqs.len() != 2 || vars.len() != 2 {
        return None;
    }
    let (x, y) = (&vars[0], &vars[1]);
    for (prod_i, other_i) in [(0, 1), (1, 0)] {
        let Some(factors) = extract_zero_product_factors(&eqs[prod_i]) else {
            continue;
        };
        let params = fresh_params(prob, 2);
        let (pk, pm) = (params.first()?.clone(), params.get(1)?.clone());
        let mut all = Vec::new();
        for (idx, (zero_expr, _)) in factors.iter().enumerate() {
            let guards: Vec<Expr> = factors
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != idx)
                .filter_map(|(_, (_, g))| g.clone())
                .collect();
            let f_syms = zero_expr.free_symbols();
            if f_syms.len() != 1 {
                return None;
            }
            let v1 = f_syms.into_iter().next()?;
            let v2 = if v1 == *x {
                y
            } else if v1 == *y {
                x
            } else {
                return None;
            };
            let branch = solve_factor_branch(zero_expr, &eqs[other_i], &v1, v2, &guards, &pk, &pm)?;
            for t in branch {
                if !all.contains(&t) {
                    all.push(t);
                }
            }
        }
        return Some(if all.is_empty() {
            TrigOutcome::NoSolution("trig_sys_no_solution")
        } else {
            TrigOutcome::Tuples(all, "trig_sys_zero_product")
        });
    }
    None
}

fn extract_zero_product_factors(eq: &Expr) -> Option<Vec<(Expr, Option<Expr>)>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let prod = if *r.as_ref() == Expr::int(0) {
        l.as_ref()
    } else if *l.as_ref() == Expr::int(0) {
        r.as_ref()
    } else {
        return None;
    };
    let Expr::Mul(raw) = prod else { return None };
    let mut out = Vec::new();
    for f in raw {
        if f.free_symbols().is_empty() {
            continue;
        }
        match f {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
                out.push((a[0].clone(), Some(a[0].clone())));
            }
            Expr::Pow(b, e) if crate::canon::eval::as_rat(e).is_some_and(|r| r.is_positive()) => {
                out.push((b.as_ref().clone(), None));
            }
            other => out.push((other.clone(), None)),
        }
    }
    (out.len() >= 2).then_some(out)
}

fn solve_factor_branch(
    zero_expr: &Expr,
    other_eq: &Expr,
    v1: &SymbolId,
    v2: &SymbolId,
    guards: &[Expr],
    pk: &SymbolId,
    pm: &SymbolId,
) -> Option<Vec<Tuple>> {
    let eq1 = Expr::rel(RelOp::Eq, zero_expr.clone(), Expr::int(0));
    let v1_sols = solve_univar_trig_eq(&eq1, v1)?;
    let mut out = Vec::new();
    for sol in v1_sols {
        for (v1_base, v1_per) in split_sol_by_eq_period(sol, other_eq, v1)? {
            let eq2_sub = canon(&sub_var(other_eq, v1, &v1_base)).ok()?;
            let v2_sols = solve_univar_trig_eq(&eq2_sub, v2)?;
            let v1_expr = match v1_per {
                Some(p) => canon(&Expr::add(vec![
                    v1_base,
                    Expr::mul(vec![p, Expr::Symbol(pk.clone())]),
                ]))
                .ok()?,
                None => v1_base,
            };
            for s2 in v2_sols {
                for v2_expr in filter_sol_guards(s2, v2, guards, pm)? {
                    let mut t = BTreeMap::new();
                    t.insert(v1.clone(), v1_expr.clone());
                    t.insert(v2.clone(), v2_expr);
                    out.push(t);
                }
            }
        }
    }
    Some(out)
}

fn split_sol_by_eq_period(
    sol: UnivarSol,
    eq: &Expr,
    var: &SymbolId,
) -> Option<Vec<(Expr, Option<Expr>)>> {
    match sol {
        UnivarSol::Finite(val) => Some(vec![(val, None)]),
        UnivarSol::Periodic { base, period } => {
            let q = detect_eq_period_mult(eq, var, &base, &period)?;
            let big_p = canon(&Expr::mul(vec![Expr::int(q), period.clone()])).ok()?;
            (0..q)
                .map(|r| {
                    let b = canon(&Expr::add(vec![
                        base.clone(),
                        Expr::mul(vec![Expr::int(r), period.clone()]),
                    ]))
                    .ok()?;
                    Some((b, Some(big_p.clone())))
                })
                .collect()
        }
    }
}

fn detect_eq_period_mult(eq: &Expr, var: &SymbolId, base: &Expr, period: &Expr) -> Option<i64> {
    let e0 = canon(&sub_var(eq, var, base)).ok()?;
    for q in [1i64, 2, 4] {
        let shifted = canon(&Expr::add(vec![
            base.clone(),
            Expr::mul(vec![Expr::int(q), period.clone()]),
        ]))
        .ok()?;
        if canon(&sub_var(eq, var, &shifted)).ok().as_ref() == Some(&e0) {
            return Some(q);
        }
    }
    None
}

fn filter_sol_guards(
    sol: UnivarSol,
    var: &SymbolId,
    guards: &[Expr],
    pm: &SymbolId,
) -> Option<Vec<Expr>> {
    let rel: Vec<&Expr> = guards
        .iter()
        .filter(|g| g.free_symbols().contains(var))
        .collect();
    match sol {
        UnivarSol::Finite(e) => {
            let ok = rel
                .iter()
                .all(|g| eval_f64(&sub_var(g, var, &e)).is_some_and(|v| v >= -1e-9));
            Some(if ok { vec![e] } else { Vec::new() })
        }
        UnivarSol::Periodic { base, period } => {
            if rel.is_empty() {
                let expr = canon(&Expr::add(vec![
                    base,
                    Expr::mul(vec![period, Expr::Symbol(pm.clone())]),
                ]))
                .ok()?;
                return Some(vec![expr]);
            }
            let q = rel.iter().try_fold(1i64, |acc, g| {
                Some(acc.max(detect_eq_period_mult(g, var, &base, &period)?))
            })?;
            let big_p = canon(&Expr::mul(vec![Expr::int(q), period.clone()])).ok()?;
            let mut out = Vec::new();
            for r in 0..q {
                let pt = canon(&Expr::add(vec![
                    base.clone(),
                    Expr::mul(vec![Expr::int(r), period.clone()]),
                ]))
                .ok()?;
                if rel
                    .iter()
                    .all(|g| eval_f64(&sub_var(g, var, &pt)).is_some_and(|v| v >= -1e-9))
                {
                    out.push(
                        canon(&Expr::add(vec![
                            pt,
                            Expr::mul(vec![big_p.clone(), Expr::Symbol(pm.clone())]),
                        ]))
                        .ok()?,
                    );
                }
            }
            Some(out)
        }
    }
}
