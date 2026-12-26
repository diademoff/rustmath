//! Independent TCB verifier for trigonometric optimization (global `R`, closed
//! interval `[a, b]`, and `|sin|+|cos|` / `|tan|+|cot|` identities).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, PeriodicFamily, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{diff, domain_check, eval, exact_eval, rat_interval, trig_v43_interval_verify};
use super::parse::{OptBounds, OptDomain, UnivarOpt};
use super::parse_mv::{eval_matches, point_in_opt_bounds};
use super::roots_cert::enum_family_in_closed;
use super::trig_poly::{
    candidate_trig_atoms, check_surd_poly_on_unit, extract_trig_poly, roots_of_surd_poly_in_unit,
    trig_eq_families,
};

/// Verifies `P(sin(kx))` or `P(cos(kx))` global extrema on `R` (value or `PeriodicSet`).
pub(super) fn verify_trig_poly_global(
    opt: &UnivarOpt,
    val: &Expr,
    witness: Option<&Expr>,
    fams: Option<&[PeriodicFamily]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if bounds.lo.is_some() || bounds.hi.is_some() {
        return false;
    }
    let Some(v_surd) = exact_eval::constant_expr_value(val) else {
        return false;
    };
    if let Some(w) = witness
        && !eval_matches(&opt.obj, &opt.var, w, val)
    {
        return false;
    }
    for (kind, freq) in candidate_trig_atoms(&opt.obj, &opt.var) {
        if let Some(coeffs) = extract_trig_poly(&opt.obj, &opt.var, kind, &freq)
            && check_surd_poly_on_unit(&coeffs, &v_surd, opt.kind.is_min())
        {
            let Some(fams) = fams else {
                return witness.is_some();
            };
            return verify_trig_periodic_argmin(
                &opt.var, kind, &freq, &coeffs, &v_surd, fams, &opt.obj, val,
            );
        }
    }
    false
}

/// Verifies smooth trig optimization on a closed finite interval `[a, b]`,
/// including scaled positive-sign `k * |g(x)|` forms.
pub(super) fn verify_trig_interval(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    let (Some((lo, true)), Some((hi, true))) = (&bounds.lo, &bounds.hi) else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    if verify_smooth_trig_on_closed(opt, val, lo, hi, arg_pts) {
        return true;
    }
    verify_pos_abs_trig_on_closed(opt, val, bounds, lo, hi, arg_pts)
}

fn verify_smooth_trig_on_closed(
    opt: &UnivarOpt,
    val: &Expr,
    lo: &Expr,
    hi: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let Ok(df) = diff::differentiate(&opt.obj, &opt.var) else {
        return false;
    };
    for (kind, freq) in candidate_trig_atoms(&df, &opt.var) {
        let Some(coeffs) = extract_trig_poly(&df, &opt.var, kind, &freq) else {
            continue;
        };
        let Some(u_roots) = roots_of_surd_poly_in_unit(&coeffs) else {
            continue;
        };
        let Some(mut candidates) = enumerate_trig_candidates(kind, &freq, &u_roots, lo, hi) else {
            continue;
        };
        candidates.push(lo.clone());
        candidates.push(hi.clone());
        if check_interval_candidates(opt, val, &candidates, arg_pts) {
            return true;
        }
    }
    false
}

/// Unwraps `c * |g(x)|` (`c > 0` constant) when `g(x) >= 0` everywhere on `[lo, hi]`.
fn verify_pos_abs_trig_on_closed(
    opt: &UnivarOpt,
    val: &Expr,
    bounds: &OptBounds,
    lo: &Expr,
    hi: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let Some((scale, inner)) = peel_pos_const_abs(&opt.obj) else {
        return false;
    };
    let Ok(dg) = diff::differentiate(inner, &opt.var) else {
        return false;
    };
    for (kind, freq) in candidate_trig_atoms(&dg, &opt.var) {
        let Some(coeffs) = extract_trig_poly(&dg, &opt.var, kind, &freq) else {
            continue;
        };
        let Some(u_roots) = roots_of_surd_poly_in_unit(&coeffs) else {
            continue;
        };
        let Some(mut cands) = enumerate_trig_candidates(kind, &freq, &u_roots, lo, hi) else {
            continue;
        };
        cands.push(lo.clone());
        cands.push(hi.clone());
        let nonneg = cands.iter().all(|pt| {
            let v = trig_v43_interval_verify::simplify_const(
                &domain_check::substitute_expr(inner, &opt.var, pt),
                0,
            );
            trig_v43_interval_verify::cmp_const_real(&v, &Expr::int(0))
                .is_some_and(|o| o != Ordering::Less)
        });
        if !nonneg {
            continue;
        }
        let unwrapped = UnivarOpt {
            kind: opt.kind,
            var: opt.var.clone(),
            domain: OptDomain::Interval(bounds.clone()),
            obj: Expr::mul(vec![scale.clone(), inner.clone()]),
        };
        if check_interval_candidates(&unwrapped, val, &cands, arg_pts) {
            return true;
        }
    }
    false
}

fn peel_pos_const_abs(expr: &Expr) -> Option<(Expr, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => Some((Expr::int(1), &a[0])),
        Expr::Mul(xs) => {
            let mut abs_inner = None;
            let mut consts = Vec::new();
            for x in xs {
                if let Expr::Func(FuncKind::Abs, a) = x
                    && a.len() == 1
                    && abs_inner.is_none()
                {
                    abs_inner = Some(&a[0]);
                } else if x.free_symbols().is_empty() {
                    consts.push(x.clone());
                } else {
                    return None;
                }
            }
            let inner = abs_inner?;
            let scale = match consts.len() {
                0 => Expr::int(1),
                1 => consts.remove(0),
                _ => Expr::mul(consts),
            };
            rat_interval::is_interval_positive(&scale).then_some((scale, inner))
        }
        _ => None,
    }
}

fn check_interval_candidates(
    opt: &UnivarOpt,
    val: &Expr,
    candidates: &[Expr],
    arg_pts: Option<&[Expr]>,
) -> bool {
    let mut optimal = Vec::new();
    for pt in candidates {
        let raw = domain_check::substitute_expr(&opt.obj, &opt.var, pt);
        let fv = trig_v43_interval_verify::simplify_const(&raw, 0);
        let Some(ord) = trig_v43_interval_verify::cmp_const_real(&fv, val) else {
            return false;
        };
        let ok = if opt.kind.is_min() {
            ord != Ordering::Less
        } else {
            ord != Ordering::Greater
        };
        if !ok {
            return false;
        }
        if ord == Ordering::Equal
            && !optimal
                .iter()
                .any(|p| trig_v43_interval_verify::const_eq(p, pt))
        {
            optimal.push(pt.clone());
        }
    }
    let Some(pts) = arg_pts else {
        return !optimal.is_empty();
    };
    pts.len() == optimal.len()
        && pts.iter().all(|p| {
            optimal
                .iter()
                .any(|o| trig_v43_interval_verify::const_eq(p, o))
        })
}

/// Verifies `|sin(ax+b)| + |cos(ax+b)|` and `c1*|tan(ax+b)| + c2*|cot(ax+b)|`.
pub(super) fn verify_abs_trig(opt: &UnivarOpt, val: &Expr, witness: &Expr) -> bool {
    if !eval_matches(&opt.obj, &opt.var, witness, val) {
        return false;
    }
    if is_abs_sin_plus_cos(&opt.obj, &opt.var) {
        let expected = if opt.kind.is_min() {
            Expr::int(1)
        } else {
            Expr::func(FuncKind::Sqrt, vec![Expr::int(2)])
        };
        return trig_v43_interval_verify::const_eq(val, &expected);
    }
    if let Some((c1, c2)) = as_abs_tan_plus_cot(&opt.obj, &opt.var)
        && opt.kind.is_min()
    {
        let Ok(prod) = c1.checked_mul(&c2) else {
            return false;
        };
        let Ok(root) = QuadSurd::from_sqrt_rat(&prod) else {
            return false;
        };
        let Ok(expected) = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(&root) else {
            return false;
        };
        return trig_v43_interval_verify::const_eq(val, &expected.to_expr());
    }
    false
}

fn is_abs_sin_plus_cos(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Add(items) = expr else {
        return false;
    };
    let [a, b] = items.as_slice() else {
        return false;
    };
    fn extract(e: &Expr) -> Option<(FuncKind, &Expr)> {
        match e {
            Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => match &xs[0] {
                Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), u) if u.len() == 1 => {
                    Some((*k, &u[0]))
                }
                _ => None,
            },
            _ => None,
        }
    }
    let (Some((k1, u1)), Some((k2, u2))) = (extract(a), extract(b)) else {
        return false;
    };
    k1 != k2 && eval::equivalent(u1, u2) && is_nonconst_linear(u1, var)
}

fn as_abs_tan_plus_cot(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    fn extract(e: &Expr) -> Option<(Rat, FuncKind, &Expr)> {
        let (coeff, core) = match e {
            Expr::Mul(xs) if xs.len() == 2 => {
                if let Some(r) = exact_eval::constant_rational(&xs[0]) {
                    (r, &xs[1])
                } else {
                    let r = exact_eval::constant_rational(&xs[1])?;
                    (r, &xs[0])
                }
            }
            other => (Rat::one(), other),
        };
        if !coeff.is_positive() {
            return None;
        }
        let Expr::Func(FuncKind::Abs, xs) = core else {
            return None;
        };
        let [Expr::Func(k @ (FuncKind::Tan | FuncKind::Cot), u)] = xs.as_slice() else {
            return None;
        };
        (u.len() == 1).then_some((coeff, *k, &u[0]))
    }
    let (c1, k1, u1) = extract(a)?;
    let (c2, k2, u2) = extract(b)?;
    (k1 != k2 && eval::equivalent(u1, u2) && is_nonconst_linear(u1, var)).then_some((c1, c2))
}

fn is_nonconst_linear(expr: &Expr, var: &SymbolId) -> bool {
    UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|p| p.degree() == Some(1))
}

#[allow(clippy::too_many_arguments)]
fn verify_trig_periodic_argmin(
    var: &SymbolId,
    kind: FuncKind,
    freq: &Rat,
    coeffs: &[QuadSurd],
    v_surd: &QuadSurd,
    claimed: &[PeriodicFamily],
    obj: &Expr,
    val_expr: &Expr,
) -> bool {
    if claimed.is_empty() {
        return false;
    }
    let Some(expected_fams) = expected_trig_fams(kind, freq, coeffs, v_surd) else {
        return false;
    };
    let Ok(mut lcm) = Rat::from_i64(2).checked_div(freq) else {
        return false;
    };
    let Some(clm) = trig_v43_interval_verify::parse_fams(claimed, var, true, &mut lcm) else {
        return false;
    };
    let (Some(exp_pts), Some(clm_pts)) = (
        trig_v43_interval_verify::expand_fams(&expected_fams, &lcm, false),
        trig_v43_interval_verify::expand_fams(&clm, &lcm, true),
    ) else {
        return false;
    };
    let bij = exp_pts.len() == clm_pts.len()
        && clm_pts.iter().all(|c| {
            exp_pts
                .iter()
                .any(|e| trig_v43_interval_verify::congruent_mod(c, e, &lcm))
        })
        && exp_pts.iter().all(|e| {
            clm_pts
                .iter()
                .any(|c| trig_v43_interval_verify::congruent_mod(c, e, &lcm))
        });
    bij && claimed
        .iter()
        .all(|f| eval_matches(obj, var, &f.base, val_expr))
}

fn expected_trig_fams(
    kind: FuncKind,
    freq: &Rat,
    coeffs: &[QuadSurd],
    v_surd: &QuadSurd,
) -> Option<Vec<(Expr, Rat)>> {
    let mut shifted = coeffs.to_vec();
    shifted[0] = shifted[0].checked_sub(v_surd).ok()?;
    let u_roots = roots_of_surd_poly_in_unit(&shifted)?;
    let mut out = Vec::new();
    for u in &u_roots {
        out.extend(trig_eq_families(kind, freq, u)?);
    }
    (!out.is_empty()).then_some(out)
}

fn enumerate_trig_candidates(
    kind: FuncKind,
    freq: &Rat,
    u_roots: &[QuadSurd],
    lo: &Expr,
    hi: &Expr,
) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for u in u_roots {
        for (base, per_pi) in trig_eq_families(kind, freq, u)? {
            let per = trig_v43_interval_verify::pi_mul(per_pi);
            for p in enum_family_in_closed(&base, &per, lo, hi)? {
                if !out
                    .iter()
                    .any(|prev| trig_v43_interval_verify::const_eq(prev, &p))
                {
                    out.push(p);
                }
            }
        }
    }
    Some(out)
}
