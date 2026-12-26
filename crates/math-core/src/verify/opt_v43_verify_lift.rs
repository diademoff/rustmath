//! Independent TCB verifier for monotone sqrt-diff and positive cube-root power lifts.

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Domain, Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{
    calc_deriv_equiv, domain_check, exact_eval, multisurd, rat_interval, rational_eval,
    trig_v43_interval_verify,
};
use super::parse::{OptDomain, UnivarOpt};
use super::parse_mv::{eval_matches, point_in_opt_bounds};
use super::sturm_cert::{
    poly_nonneg_on, poly_strictly_pos_open, rational_bound_surd_on, rational_bounds,
};
use super::univar_cert::extract_scaled_sqrt;

/// Dispatches monotone sqrt-diff and cube-root power-lift certificates.
pub(super) fn verify_univar_lift(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    verify_sqrt_diff_monotone(opt, val, witness, arg_pts)
        || verify_pos_power_lift_opt(opt, val, witness, arg_pts)
}

/// Verifies `sqrt(A(x)) - sqrt(B(x))` on `[lo, hi]` when `A - B = C > 0` and `B'` has fixed sign.
fn verify_sqrt_diff_monotone(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    let (Some((lo_e, true)), Some((hi_e, true))) = (&bounds.lo, &bounds.hi) else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let (Some(lo), Some(hi)) = (
        exact_eval::constant_rational(lo_e),
        exact_eval::constant_rational(hi_e),
    ) else {
        return false;
    };
    let Some((a, b)) = parse_sqrt_minus_sqrt(&opt.obj, &opt.var) else {
        return false;
    };
    let Ok(diff_ab) = a.checked_sub(&b) else {
        return false;
    };
    let Some(c) = (diff_ab.degree() == Some(0)).then(|| diff_ab.coeff(0)) else {
        return false;
    };
    if !c.is_positive() || !poly_nonneg_on(&b, Some(&lo), Some(&hi)) {
        return false;
    }
    let Ok(db) = b.derivative() else {
        return false;
    };
    let b_inc = poly_strictly_pos_open(&db, Some(&lo), Some(&hi));
    let b_dec = db
        .checked_neg()
        .is_ok_and(|nd| poly_strictly_pos_open(&nd, Some(&lo), Some(&hi)));
    if !b_inc && !b_dec {
        return false;
    }
    let best_pt = if opt.kind.is_min() == b_inc {
        hi_e
    } else {
        lo_e
    };
    eval_matches(&opt.obj, &opt.var, best_pt, val)
        && arg_pts.is_none_or(|pts| {
            pts.len() == 1 && trig_v43_interval_verify::const_eq(&pts[0], best_pt)
        })
}

fn parse_sqrt_minus_sqrt(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    let Expr::Add(xs) = expr else {
        return None;
    };
    let [t1, t2] = xs.as_slice() else {
        return None;
    };
    let (c1, p1) = extract_scaled_sqrt(t1, var)?;
    let (c2, p2) = extract_scaled_sqrt(t2, var)?;
    if c1 == Rat::one() && c2 == Rat::from_i64(-1) {
        Some((p1, p2))
    } else if c2 == Rat::one() && c1 == Rat::from_i64(-1) {
        Some((p2, p1))
    } else {
        None
    }
}

/// Verifies `f(x) > 0` on `x > 0` by substituting `x = u^3` and lifting `f(x)^3` to `Q(x)`.
fn verify_pos_power_lift_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if arg_pts.is_some()
        || point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
        || !rat_interval::is_interval_positive(val)
    {
        return false;
    }
    let Some((lo, hi)) = rational_bounds(bounds) else {
        return false;
    };
    if !lo.as_ref().is_some_and(Rat::is_positive) {
        return false;
    }
    let val_cubed = Expr::pow(val.clone(), Expr::int(3));
    let v_pow = exact_eval::constant_expr_value(&val_cubed).or_else(|| {
        multisurd::eval_prime_power(&val_cubed, 0)
            .filter(|pp| pp.frac_exps.is_empty())
            .map(|pp| QuadSurd::from_rat(&pp.coeff))
    });
    let (Some(v_surd), Some((num_a, den_a))) = (v_pow, cube_lift_rational(&opt.obj, &opt.var))
    else {
        return false;
    };
    rational_bound_surd_on(
        &num_a,
        &den_a,
        &v_surd,
        opt.kind.is_min(),
        lo.as_ref(),
        hi.as_ref(),
    )
}

fn cube_lift_rational(obj: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    let u = SymbolId::new("__u_cube");
    let mut dom_u = Domain::real();
    dom_u.insert(Constraint::positive(Expr::Symbol(u.clone())));
    let sub_u =
        domain_check::substitute_expr(obj, var, &Expr::pow(Expr::Symbol(u.clone()), Expr::int(3)));
    let stripped = strip_signed_abs_u(&sub_u, &u, &dom_u)?;
    let reduced = simplify_u_cube_roots(&stripped, &u)?;
    if !calc_deriv_equiv::equivalent_in_domain(&stripped, &reduced, &dom_u) {
        return None;
    }
    let (nu, du) = rational_eval::univariate_fraction(&reduced, &Expr::int(0), &u)?;
    let (p_r, p_a) = factor_u_cube_poly(&nu)?;
    let (q_r, q_a) = factor_u_cube_poly(&du)?;
    let (p3, q3) = (cube_poly(&p_a)?, cube_poly(&q_a)?);
    let shift = p_r as i64 - q_r as i64;
    if shift >= 0 {
        Some((mul_by_var_pow(&p3, shift as usize)?, q3))
    } else {
        Some((p3, mul_by_var_pow(&q3, (-shift) as usize)?))
    }
}

fn strip_signed_abs_u(expr: &Expr, u: &SymbolId, dom_u: &Domain) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            let inner = strip_signed_abs_u(&a[0], u, dom_u)?;
            let red = simplify_u_cube_roots(&inner, u)?;
            if !calc_deriv_equiv::equivalent_in_domain(&inner, &red, dom_u) {
                return None;
            }
            let (n, d) = rational_eval::univariate_fraction(&red, &Expr::int(0), u)?;
            let (zero_s, zero_r) = (QuadSurd::from_rat(&Rat::zero()), Rat::zero());
            if rational_bound_surd_on(&n, &d, &zero_s, true, Some(&zero_r), None) {
                Some(inner)
            } else if rational_bound_surd_on(&n, &d, &zero_s, false, Some(&zero_r), None) {
                Some(Expr::mul(vec![Expr::int(-1), inner]))
            } else {
                None
            }
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| strip_signed_abs_u(x, u, dom_u))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| strip_signed_abs_u(x, u, dom_u))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            strip_signed_abs_u(b, u, dom_u)?,
            e.as_ref().clone(),
        )),
        other => Some(other.clone()),
    }
}

fn simplify_u_cube_roots(expr: &Expr, u: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let deg = exact_eval::as_int(&a[0])?.to_i64()?;
            let inner = simplify_u_cube_roots(&a[1], u)?;
            let exp = u_monomial_exp(&inner, u)?;
            (deg > 0 && exp % deg == 0)
                .then(|| Expr::pow(Expr::Symbol(u.clone()), Expr::int(exp / deg)))
        }
        Expr::Pow(b, e) => {
            let base = simplify_u_cube_roots(b, u)?;
            if let Some(r) = exact_eval::constant_rational(e)
                && !r.is_integer()
                && let Some(k) = u_monomial_exp(&base, u)
                && let Ok(prod) = r.checked_mul(&Rat::from_i64(k))
                && prod.is_integer()
            {
                return Some(Expr::pow(Expr::Symbol(u.clone()), Expr::Int(prod.numer())));
            }
            Some(Expr::pow(base, e.as_ref().clone()))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| simplify_u_cube_roots(x, u))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| simplify_u_cube_roots(x, u))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        other => Some(other.clone()),
    }
}

fn u_monomial_exp(expr: &Expr, u: &SymbolId) -> Option<i64> {
    match expr {
        Expr::Symbol(s) if s == u => Some(1),
        Expr::Pow(b, e) => {
            let k = exact_eval::as_int(e)?.to_i64()?;
            u_monomial_exp(b, u)?.checked_mul(k)
        }
        _ => None,
    }
}

fn factor_u_cube_poly(p: &UniPoly) -> Option<(usize, UniPoly)> {
    let mut rem_mod: Option<usize> = None;
    for (deg, c) in p.coeffs().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let m = deg % 3;
        match rem_mod {
            None => rem_mod = Some(m),
            Some(prev) if prev != m => return None,
            Some(_) => {}
        }
    }
    let r = rem_mod.unwrap_or(0);
    let max_a = p.coeffs().len().saturating_sub(1).saturating_sub(r) / 3;
    let mut coeffs = vec![Rat::zero(); max_a + 1];
    for (deg, c) in p.coeffs().iter().enumerate() {
        if !c.is_zero() {
            coeffs[(deg - r) / 3] = c.clone();
        }
    }
    Some((r, UniPoly::from_coeffs(coeffs).ok()?))
}

fn cube_poly(p: &UniPoly) -> Option<UniPoly> {
    p.checked_mul(p).ok()?.checked_mul(p).ok()
}

fn mul_by_var_pow(p: &UniPoly, shift: usize) -> Option<UniPoly> {
    let mut coeffs = vec![Rat::zero(); shift];
    coeffs.extend(p.coeffs().iter().cloned());
    UniPoly::from_coeffs(coeffs).ok()
}
