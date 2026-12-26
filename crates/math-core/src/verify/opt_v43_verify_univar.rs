//! Independent TCB verifier for non-polynomial algebraic 1-variable optimization:
//! even powers, rational-derivative MVT, and single-sqrt Sturm certificates.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{
    diff, domain_check, exact_eval, interval_roots, rational_eval, sturm, trig_v43_interval_verify,
};
use super::parse::{OptBounds, OptDomain, UnivarOpt};
use super::parse_mv::{eval_matches, point_in_opt_bounds, rat_to_expr};
use super::sturm_cert::{
    poly_nonneg_on, rational_bounds, rational_eq_count, root_count_open, sample_in_open,
};

/// Tries algebraic non-polynomial 1-variable TCB certificates.
pub(super) fn verify_univar_extra(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    verify_even_power_opt(opt, val, witness, arg_pts)
        || verify_rational_deriv_opt(opt, val, witness, arg_pts)
        || verify_single_sqrt_opt(opt, val, witness, arg_pts)
}

/// Verifies `min c * (g(x))^(2k) = 0` (`c > 0`, `k >= 1`) without expanding high powers.
fn verify_even_power_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    if !opt.kind.is_min() || !trig_v43_interval_verify::const_eq(val, &Expr::int(0)) {
        return false;
    }
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let Some((coeff, base, exp)) = peel_pos_even_power(&opt.obj) else {
        return false;
    };
    if !coeff.is_positive() || exp < 2 || exp % 2 != 0 {
        return false;
    }
    let Some(pts) = arg_pts else {
        return true;
    };
    let Some((n, d)) = rational_eval::univariate_fraction(&base, &Expr::int(0), &opt.var) else {
        return false;
    };
    let zero = QuadSurd::from_rat(&Rat::zero());
    pts.iter().all(|p| {
        point_in_opt_bounds(p, bounds) == Some(true) && eval_matches(&opt.obj, &opt.var, p, val)
    }) && rational_eq_count(&n, &d, &zero, bounds) == Some(pts.len())
}

fn peel_pos_even_power(expr: &Expr) -> Option<(Rat, Expr, i64)> {
    match expr {
        Expr::Pow(b, e) => {
            let k = exact_eval::as_int(e)?.to_i64()?;
            Some((Rat::one(), b.as_ref().clone(), k))
        }
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut pow_part: Option<(Expr, i64)> = None;
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if let Expr::Pow(b, e) = x
                    && let Some(k) = exact_eval::as_int(e).and_then(Int::to_i64)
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

/// Verifies smooth `f` whose derivative `f'(x)` is a rational function via Sturm sign chart + MVT.
fn verify_rational_deriv_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let Some((lo, hi)) = rational_bounds(bounds) else {
        return false;
    };
    let Ok(df) = diff::differentiate(&opt.obj, &opt.var) else {
        return false;
    };
    let Some((n, d)) = rational_eval::univariate_fraction(&df, &Expr::int(0), &opt.var) else {
        return false;
    };
    if root_count_open(&d, lo.as_ref(), hi.as_ref()) != Some(0) {
        return false;
    }
    let Some(roots) = interval_roots::roots_of(&n) else {
        return false;
    };
    if sturm::real_root_count(&n).ok() != Some(roots.len()) {
        return false;
    }
    let mut crit: Vec<Rat> = Vec::new();
    for rt in roots {
        if !rt.b().is_zero() {
            return false;
        }
        let r = rt.a().clone();
        if lo.as_ref().is_none_or(|a| &r > a) && hi.as_ref().is_none_or(|b| &r < b) {
            crit.push(r);
        }
    }
    crit.sort();
    crit.dedup();
    verify_mvt_pieces(opt, val, bounds, &lo, &hi, &crit, &n, &d, arg_pts)
}

#[allow(clippy::too_many_arguments)]
fn verify_mvt_pieces(
    opt: &UnivarOpt,
    val: &Expr,
    bounds: &OptBounds,
    lo: &Option<Rat>,
    hi: &Option<Rat>,
    crit: &[Rat],
    n: &UniPoly,
    d: &UniPoly,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let pieces = super::sturm_cert::build_piece_intervals(lo, hi, crit);
    let mut opt_pts = Vec::new();
    for (p_lo, p_hi) in &pieces {
        let Some(end_expr) = mvt_piece_best_end(opt, p_lo, p_hi, n, d) else {
            return false;
        };
        let fv = trig_v43_interval_verify::simplify_const(
            &domain_check::substitute_expr(&opt.obj, &opt.var, &end_expr),
            0,
        );
        let Some(ord) = trig_v43_interval_verify::cmp_const_real(&fv, val) else {
            return false;
        };
        if (opt.kind.is_min() && ord == Ordering::Less)
            || (!opt.kind.is_min() && ord == Ordering::Greater)
        {
            return false;
        }
        if ord == Ordering::Equal && !opt_pts.contains(&end_expr) {
            opt_pts.push(end_expr);
        }
    }
    let Some(pts) = arg_pts else {
        return !opt_pts.is_empty();
    };
    pts.len() == opt_pts.len()
        && pts.iter().all(|p| {
            point_in_opt_bounds(p, bounds) == Some(true)
                && opt_pts
                    .iter()
                    .any(|o| trig_v43_interval_verify::const_eq(p, o))
        })
}

fn mvt_piece_best_end(
    opt: &UnivarOpt,
    p_lo: &Option<Rat>,
    p_hi: &Option<Rat>,
    n: &UniPoly,
    d: &UniPoly,
) -> Option<Expr> {
    let s = sample_in_open(p_lo.as_ref(), p_hi.as_ref())?;
    let (nv, dv) = (n.eval_rat(&s).ok()?, d.eval_rat(&s).ok()?);
    if nv.is_zero() || dv.is_zero() {
        return None;
    }
    let increasing = nv.is_positive() == dv.is_positive();
    let end = if opt.kind.is_min() == increasing {
        p_lo.as_ref()?
    } else {
        p_hi.as_ref()?
    };
    Some(rat_to_expr(end))
}

/// Verifies `k * sqrt(A(x)) + B(x)` (`k != 0`, `A, B` polynomials over `Rat`) via Sturm.
fn verify_single_sqrt_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let (Some(v_rat), Some((lo, hi))) =
        (exact_eval::constant_rational(val), rational_bounds(bounds))
    else {
        return false;
    };
    let Some((k, a_poly, b_poly)) = split_single_sqrt_poly(&opt.obj, &opt.var) else {
        return false;
    };
    if !poly_nonneg_on(&a_poly, lo.as_ref(), hi.as_ref()) {
        return false;
    }
    let Ok(inv_k) = k.checked_recip() else {
        return false;
    };
    let Ok(rhs) = UniPoly::constant(v_rat)
        .checked_sub(&b_poly)
        .and_then(|p| p.checked_scale(&inv_k))
    else {
        return false;
    };
    let ge_mode = opt.kind.is_min() == k.is_positive();
    let Ok(rhs_sq) = rhs.checked_mul(&rhs) else {
        return false;
    };
    let bound_ok = if ge_mode {
        a_poly
            .checked_sub(&rhs_sq)
            .is_ok_and(|d| poly_nonneg_on(&d, lo.as_ref(), hi.as_ref()))
    } else {
        poly_nonneg_on(&rhs, lo.as_ref(), hi.as_ref())
            && rhs_sq
                .checked_sub(&a_poly)
                .is_ok_and(|d| poly_nonneg_on(&d, lo.as_ref(), hi.as_ref()))
    };
    if !bound_ok {
        return false;
    }
    arg_pts.is_none_or(|pts| verify_single_sqrt_arg_pts(&a_poly, &rhs, &rhs_sq, bounds, pts))
}

fn verify_single_sqrt_arg_pts(
    a_poly: &UniPoly,
    rhs: &UniPoly,
    rhs_sq: &UniPoly,
    bounds: &OptBounds,
    pts: &[Expr],
) -> bool {
    let Ok(eq_poly) = a_poly.checked_sub(rhs_sq) else {
        return false;
    };
    let Some(roots) = interval_roots::roots_of(&eq_poly) else {
        return false;
    };
    if sturm::real_root_count(&eq_poly).ok() != Some(roots.len()) {
        return false;
    }
    let valid: Vec<Expr> = roots
        .into_iter()
        .filter(|r| {
            let e = r.to_expr();
            point_in_opt_bounds(&e, bounds) == Some(true)
                && rhs
                    .eval_surd(r)
                    .ok()
                    .and_then(|v| v.sign_real().ok())
                    .is_some_and(|s| s != Ordering::Less)
        })
        .map(|r| r.to_expr())
        .collect();
    pts.len() == valid.len()
        && pts.iter().all(|p| {
            valid
                .iter()
                .any(|v| trig_v43_interval_verify::const_eq(p, v))
        })
}

fn split_single_sqrt_poly(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly, UniPoly)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let mut sqrt_part: Option<(Rat, UniPoly)> = None;
    let mut poly_terms = Vec::new();
    for term in terms {
        if let Some((c, rad)) = extract_scaled_sqrt(term, var) {
            if sqrt_part.is_some() {
                return None;
            }
            sqrt_part = Some((c, rad));
        } else {
            poly_terms.push(term.clone());
        }
    }
    let (k, a_poly) = sqrt_part?;
    let b_expr = match poly_terms.len() {
        0 => Expr::int(0),
        1 => poly_terms.remove(0),
        _ => Expr::add(poly_terms),
    };
    let b_poly = UniPoly::from_expr(&b_expr, var).ok()??;
    Some((k, a_poly, b_poly))
}

pub(super) fn extract_scaled_sqrt(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    if let Expr::Func(FuncKind::Sqrt, a) = expr
        && let [rad] = a.as_slice()
    {
        return Some((Rat::one(), UniPoly::from_expr(rad, var).ok()??));
    }
    let Expr::Mul(xs) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut rad_poly = None;
    for x in xs {
        if let Some(r) = exact_eval::constant_rational(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, a) = x
            && let [rad] = a.as_slice()
            && rad_poly.is_none()
        {
            rad_poly = Some(UniPoly::from_expr(rad, var).ok()??);
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, rad_poly?))
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                flatten_add(x, out);
            }
        }
        other => out.push(other),
    }
}
