//! Independent Sturm-complete critical-point and completeness checks for
//! general piecewise-rational absolute-value inequalities (`1..=3` non-nested `|u_i(x)|`).

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::{exact_eval, interval_scan, rational_eval, sturm};

pub(super) fn has_point(critical: &[QuadSurd], target: &QuadSurd) -> bool {
    critical
        .iter()
        .any(|c| c.cmp_real(target).ok() == Some(Ordering::Equal))
}

/// Independent Sturm-complete critical points for piecewise-rational abs inequalities.
pub(super) fn rational_abs_critical_points(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<QuadSurd>> {
    let abs_args = extract_abs_args(left, right, var)?;
    let breakpoints = abs_breakpoints(&abs_args, var)?;
    let samples = interval_scan::cell_samples(&breakpoints)?;
    let mut out = breakpoints.clone();
    for (idx, sample) in samples.iter().enumerate() {
        let lo = idx.checked_sub(1).and_then(|i| breakpoints.get(i));
        let hi = breakpoints.get(idx);
        let signs = cell_signs(&abs_args, var, sample)?;
        let (l_c, r_c) = (
            replace_abs_signs(left, &signs),
            replace_abs_signs(right, &signs),
        );
        collect_raw_denom_roots(&l_c, var, &mut out)?;
        collect_raw_denom_roots(&r_c, var, &mut out)?;
        let (num, den) = rational_eval::univariate_fraction(&l_c, &r_c, var)?;
        for root in complete_poly_roots(&num)? {
            if in_open_cell(&root, lo, hi) {
                out.push(root);
            }
        }
        out.extend(complete_poly_roots(&den)?);
    }
    Some(out)
}

/// Certifies that `critical` contains every breakpoint, pole, and interior root of
/// `left op right`, including higher-degree numerator polynomials whose quadratic
/// irreducible factors are certified by exact division + Sturm root-count remainder.
pub(super) fn rational_abs_is_complete(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    let Some(abs_args) = extract_abs_args(left, right, var) else {
        return false;
    };
    let Some(breakpoints) = abs_breakpoints(&abs_args, var) else {
        return false;
    };
    if !breakpoints.iter().all(|p| has_point(critical, p)) {
        return false;
    }
    let Some(samples) = interval_scan::cell_samples(&breakpoints) else {
        return false;
    };
    for (idx, sample) in samples.iter().enumerate() {
        let lo = idx.checked_sub(1).and_then(|i| breakpoints.get(i));
        let hi = breakpoints.get(idx);
        let Some(signs) = cell_signs(&abs_args, var, sample) else {
            return false;
        };
        let (l_c, r_c) = (
            replace_abs_signs(left, &signs),
            replace_abs_signs(right, &signs),
        );
        let mut raw_poles = Vec::new();
        if collect_raw_denom_roots(&l_c, var, &mut raw_poles).is_none()
            || collect_raw_denom_roots(&r_c, var, &mut raw_poles).is_none()
            || !raw_poles.iter().all(|p| has_point(critical, p))
        {
            return false;
        }
        let Some((num, den)) = rational_eval::univariate_fraction(&l_c, &r_c, var) else {
            return false;
        };
        if !poly_roots_covered(&num, critical, lo, hi)
            || !poly_roots_covered(&den, critical, None, None)
        {
            return false;
        }
    }
    true
}

fn extract_abs_args(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let mut abs_args = Vec::new();
    collect_abs_args(left, var, &mut abs_args);
    collect_abs_args(right, var, &mut abs_args);
    (!abs_args.is_empty() && abs_args.len() <= 3 && !abs_args.iter().any(has_any_abs))
        .then_some(abs_args)
}

fn abs_breakpoints(abs_args: &[Expr], var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let mut breakpoints = Vec::new();
    for arg in abs_args {
        let (num, den) = rational_eval::univariate_fraction(arg, &Expr::int(0), var)?;
        breakpoints.extend(complete_poly_roots(&num)?);
        breakpoints.extend(complete_poly_roots(&den)?);
    }
    interval_scan::sorted_critical(breakpoints)
}

fn in_open_cell(r: &QuadSurd, lo: Option<&QuadSurd>, hi: Option<&QuadSurd>) -> bool {
    lo.is_none_or(|l| r.cmp_real(l).ok() == Some(Ordering::Greater))
        && hi.is_none_or(|h| r.cmp_real(h).ok() == Some(Ordering::Less))
}

fn cell_signs(abs_args: &[Expr], var: &SymbolId, sample: &QuadSurd) -> Option<Vec<(Expr, i64)>> {
    let mut signs = Vec::with_capacity(abs_args.len());
    for arg in abs_args {
        let val = exact_eval::eval_at_point(arg, var, sample)?;
        let s = if val.sign_real().ok()? == Ordering::Less {
            -1
        } else {
            1
        };
        signs.push((arg.clone(), s));
    }
    Some(signs)
}

fn collect_raw_denom_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) -> Option<()> {
    match expr {
        Expr::Pow(b, e) => {
            if matches!(e.as_ref(), Expr::Int(v) if v.is_negative())
                && b.free_symbols().contains(var)
            {
                let (num, den) = rational_eval::univariate_fraction(b, &Expr::int(0), var)?;
                out.extend(complete_poly_roots(&num)?);
                out.extend(complete_poly_roots(&den)?);
            }
            collect_raw_denom_roots(b, var, out)?;
            collect_raw_denom_roots(e, var, out)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs
            .iter()
            .try_for_each(|x| collect_raw_denom_roots(x, var, out)),
        _ => Some(()),
    }
}

fn poly_roots_covered(
    poly: &UniPoly,
    critical: &[QuadSurd],
    lo: Option<&QuadSurd>,
    hi: Option<&QuadSurd>,
) -> bool {
    if poly.is_zero() {
        return true;
    }
    if let Some(roots) = complete_poly_roots(poly) {
        return roots
            .iter()
            .filter(|r| in_open_cell(r, lo, hi))
            .all(|r| has_point(critical, r));
    }
    // Divide out minimal linear/quadratic factors of claimed critical roots and Sturm-certify the remainder.
    let mut rem = poly.clone();
    for pt in critical {
        if rem.eval_surd(pt).ok().is_none_or(|v| !v.is_zero()) {
            continue;
        }
        let Some(factor) = minimal_poly(pt) else {
            continue;
        };
        while let Ok((q, r)) = rem.checked_div_rem(&factor)
            && r.is_zero()
        {
            rem = q;
        }
    }
    if sturm::real_root_count(&rem) == Ok(0) {
        return true;
    }
    complete_poly_roots(&rem).is_some_and(|rs| rs.iter().all(|r| !in_open_cell(r, lo, hi)))
}

fn minimal_poly(pt: &QuadSurd) -> Option<UniPoly> {
    if pt.b().is_zero() {
        return UniPoly::from_coeffs(vec![pt.a().neg_val(), Rat::one()]).ok();
    }
    let a2 = pt.a().checked_mul(pt.a()).ok()?;
    let b2d = pt
        .b()
        .checked_mul(pt.b())
        .ok()?
        .checked_mul(&Rat::from_int(pt.d().clone()))
        .ok()?;
    let c0 = a2.checked_sub(&b2d).ok()?;
    let c1 = Rat::from_i64(-2).checked_mul(pt.a()).ok()?;
    UniPoly::from_coeffs(vec![c0, c1, Rat::one()]).ok()
}

fn complete_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let roots = interval_scan::roots_of(poly)?;
    (sturm::real_root_count(poly) == Ok(roots.len())).then_some(roots)
}

fn collect_abs_args(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if args[0].free_symbols().contains(var) && !out.contains(&args[0]) {
                out.push(args[0].clone());
            }
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().for_each(|i| collect_abs_args(i, var, out));
        }
        Expr::Pow(b, e) => {
            collect_abs_args(b, var, out);
            collect_abs_args(e, var, out);
        }
        _ => {}
    }
}

fn has_any_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(has_any_abs)
}

fn replace_abs_signs(expr: &Expr, signs: &[(Expr, i64)]) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if let Some((_, s)) = signs.iter().find(|(a, _)| a == &args[0]) {
                return if *s < 0 {
                    Expr::mul(vec![Expr::int(-1), args[0].clone()])
                } else {
                    args[0].clone()
                };
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(|i| replace_abs_signs(i, signs)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| replace_abs_signs(i, signs)).collect()),
        Expr::Pow(b, e) => Expr::pow(replace_abs_signs(b, signs), replace_abs_signs(e, signs)),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter().map(|a| replace_abs_signs(a, signs)).collect(),
        ),
        other => other.clone(),
    }
}
