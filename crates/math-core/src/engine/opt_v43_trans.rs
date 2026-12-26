//! Algebraic non-polynomial 1-variable optimization solvers:
//! even powers, rational-derivative MVT, single-sqrt, sqrt-diff, and weighted AM-GM.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::deriv_rules::differentiate;
use super::helpers::{
    UnivarSolve, best_of_candidates, const_rat, eval_clean, poly_roots_in_bounds,
    push_closed_endpoints, rat_to_expr,
};
use super::parse::{OptDomain, UnivarOpt};
use super::trans_ext::solve_univar_trans_ext;

/// Dispatches non-polynomial and transcendental 1-variable solvers.
pub(super) fn solve_univar_trans(opt: &UnivarOpt) -> Option<UnivarSolve> {
    solve_even_power(opt)
        .or_else(|| solve_rational_deriv(opt))
        .or_else(|| solve_single_sqrt(opt))
        .or_else(|| solve_sqrt_diff(opt))
        .or_else(|| solve_weighted_amgm(opt))
        .or_else(|| solve_univar_trans_ext(opt))
}

fn solve_even_power(opt: &UnivarOpt) -> Option<UnivarSolve> {
    if !opt.kind.is_min() {
        return None;
    }
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (coeff, base, exp) = peel_pos_even_power(&opt.obj)?;
    if !coeff.is_positive() || exp < 2 || exp % 2 != 0 {
        return None;
    }
    let form = extract_rational(&base, &opt.var).ok()??;
    let pts = poly_roots_in_bounds(&form.numer, bounds)?;
    if pts.is_empty() {
        return None;
    }
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &pts)
}

fn peel_pos_even_power(expr: &Expr) -> Option<(Rat, Expr, i64)> {
    match expr {
        Expr::Pow(b, e) => Some((Rat::one(), b.as_ref().clone(), exact_int_i64(e)?)),
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut pow_part: Option<(Expr, i64)> = None;
            for x in xs {
                if let Some(r) = const_rat(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if let Expr::Pow(b, e) = x
                    && let Some(k) = exact_int_i64(e)
                    && pow_part.is_none()
                {
                    pow_part = Some((b.as_ref().clone(), k));
                } else {
                    return None;
                }
            }
            let (b, k) = pow_part?;
            Some((coeff, b, k))
        }
        _ => None,
    }
}

pub(super) fn exact_int_i64(expr: &Expr) -> Option<i64> {
    let r = const_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64()).flatten()
}

fn solve_rational_deriv(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (df, _) = differentiate(&opt.obj, &opt.var).ok()?;
    let form = extract_rational(&df, &opt.var).ok()??;
    let mut cands = poly_roots_in_bounds(&form.numer, bounds)?;
    push_closed_endpoints(bounds, &mut cands);
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &cands)
}

fn solve_single_sqrt(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (k, a_poly, b_poly) = split_single_sqrt(&opt.obj, &opt.var)?;
    let da = a_poly.derivative().ok()?;
    let db = b_poly.derivative().ok()?;
    let k_da = da.checked_scale(&k).ok()?;
    let lhs = k_da.checked_mul(&k_da).ok()?;
    let rhs = a_poly
        .checked_mul(&db.checked_mul(&db).ok()?)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let eq_poly = lhs.checked_sub(&rhs).ok()?;
    let mut cands = poly_roots_in_bounds(&eq_poly, bounds)?;
    push_closed_endpoints(bounds, &mut cands);
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &cands)
}

fn split_single_sqrt(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly, UniPoly)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let mut sq: Option<(Rat, UniPoly)> = None;
    let mut rest = Vec::new();
    for t in terms {
        if let Some((c, p)) = extract_scaled_sqrt(t, var) {
            if sq.is_some() {
                return None;
            }
            sq = Some((c, p));
        } else {
            rest.push(t.clone());
        }
    }
    let (k, a_poly) = sq?;
    let b_expr = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    Some((k, a_poly, UniPoly::from_expr(&b_expr, var).ok()??))
}

fn extract_scaled_sqrt(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    if let Expr::Func(FuncKind::Sqrt, a) = expr
        && let [rad] = a.as_slice()
    {
        return Some((Rat::one(), UniPoly::from_expr(rad, var).ok()??));
    }
    let Expr::Mul(xs) = expr else {
        return None;
    };
    let (mut coeff, mut rad_p) = (Rat::one(), None);
    for x in xs {
        if let Some(r) = const_rat(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, a) = x
            && let [rad] = a.as_slice()
            && rad_p.is_none()
        {
            rad_p = Some(UniPoly::from_expr(rad, var).ok()??);
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, rad_p?))
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, out)),
        other => out.push(other),
    }
}

fn solve_sqrt_diff(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (Some((lo, true)), Some((hi, true))) = (&bounds.lo, &bounds.hi) else {
        return None;
    };
    let Expr::Add(xs) = &opt.obj else {
        return None;
    };
    let [t1, t2] = xs.as_slice() else {
        return None;
    };
    let (c1, p1) = extract_scaled_sqrt(t1, &opt.var)?;
    let (c2, p2) = extract_scaled_sqrt(t2, &opt.var)?;
    let diff = if c1 == Rat::one() && c2 == Rat::from_i64(-1) {
        p1.checked_sub(&p2).ok()?
    } else if c2 == Rat::one() && c1 == Rat::from_i64(-1) {
        p2.checked_sub(&p1).ok()?
    } else {
        return None;
    };
    if diff.degree() != Some(0) || !diff.coeff(0).is_positive() {
        return None;
    }
    best_of_candidates(
        &opt.obj,
        &opt.var,
        opt.kind,
        bounds,
        &[lo.clone(), hi.clone()],
    )
}

fn solve_weighted_amgm(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let (a, p, b, q) = parse_amgm_laurent(opt)?;
    let total = p + q;
    let x_pow = b
        .checked_mul(&Rat::from_i64(q))
        .ok()?
        .checked_div(&a.checked_mul(&Rat::from_i64(p)).ok()?)
        .ok()?;
    let w = Expr::func(FuncKind::Root, vec![Expr::int(total), rat_to_expr(&x_pow)]);
    let factor = a
        .checked_mul(&Rat::from_i64(total))
        .ok()?
        .checked_div(&Rat::from_i64(p))
        .ok()?;
    let (root_deg, exp) = if p % 2 == 0 {
        (total, i32::try_from(p / 2).ok()?)
    } else {
        (2 * total, i32::try_from(p).ok()?)
    };
    let rad = x_pow.checked_pow(exp).ok()?;
    let val = Expr::mul(vec![
        Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&factor)]),
        Expr::func(FuncKind::Root, vec![Expr::int(root_deg), rat_to_expr(&rad)]),
    ]);
    Some(UnivarSolve {
        val: eval_clean(&val),
        pts: vec![eval_clean(&w)],
        periodic: None,
    })
}

fn parse_amgm_laurent(opt: &UnivarOpt) -> Option<(Rat, i64, Rat, i64)> {
    if !opt.kind.is_min() {
        return None;
    }
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (Some((lo, false)), None) = (&bounds.lo, &bounds.hi) else {
        return None;
    };
    if const_rat(lo) != Some(Rat::zero()) {
        return None;
    }
    let Expr::Func(FuncKind::Sqrt, args) = &opt.obj else {
        return None;
    };
    let [Expr::Add(xs)] = args.as_slice() else {
        return None;
    };
    let [t1, t2] = xs.as_slice() else {
        return None;
    };
    let ((c1, e1), (c2, e2)) = (
        monomial_laurent(t1, &opt.var)?,
        monomial_laurent(t2, &opt.var)?,
    );
    if !c1.is_positive() || !c2.is_positive() {
        return None;
    }
    if e1 > 0 && e2 < 0 {
        Some((c1, e1, c2, -e2))
    } else if e2 > 0 && e1 < 0 {
        Some((c2, e2, c1, -e1))
    } else {
        None
    }
}

fn monomial_laurent(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Pow(b, e) => {
            if let Some(r) = const_rat(expr) {
                return Some((r, 0));
            }
            let (cb, eb) = monomial_laurent(b, var)?;
            let k = exact_int_i64(e)?;
            let k32 = i32::try_from(k).ok()?;
            Some((cb.checked_pow(k32).ok()?, eb.checked_mul(k)?))
        }
        Expr::Mul(xs) => {
            let (mut c, mut e) = (Rat::one(), 0i64);
            for x in xs {
                let (cx, ex) = monomial_laurent(x, var)?;
                c = c.checked_mul(&cx).ok()?;
                e = e.checked_add(ex)?;
            }
            Some((c, e))
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let (c, e) = monomial_laurent(&a[0], var)?;
            if e % 2 != 0 {
                return None;
            }
            Some((c.checked_exact_sqrt().ok()??, e / 2))
        }
        other => const_rat(other).map(|r| (r, 0)),
    }
}
