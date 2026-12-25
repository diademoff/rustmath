//! Independent TCB verification for prime-vector polynomial & homogeneous exponential substitutions.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{eq_matches_zero, opaque_diff_is_zero, verify_common_base_nonpoly};
use super::exp_subst_eval::{
    add_scaled_vec, const_base_primes, eval_const_exp_rat, flatten_mul_expr, rat_expr,
    rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::interval_roots;

const MAX_DEGREE: usize = 4;

type PrimeVec = BTreeMap<i64, Rat>;
type TermList = Vec<(Rat, PrimeVec)>;

/// Verifies `ExpSameBase` reductions from `exp_subst_eq` independently.
pub(crate) fn check_exp_subst_step(
    left: &Expr,
    right: &Expr,
    after_l: &Expr,
    after_r: &Expr,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    if verify_common_base_nonpoly(left, right, after_l, after_r, var)
        || verify_poly_subst(left, right, after_l, after_r, var)
    {
        return None;
    }
    Some(VerifyFailure::NonZeroResidual)
}

fn split_linear_in_u(exp: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Rat)> {
    let mut flat = Vec::new();
    flatten_add_expr(exp, &mut flat);
    let (mut shift, mut var_parts) = (Rat::zero(), Vec::new());
    for item in flat {
        if let Some(r) = eval_const_exp_rat(&item, 0) {
            shift = shift.checked_add(&r).ok()?;
        } else if item.free_symbols().contains(var) {
            var_parts.push(item);
        } else {
            return None;
        }
    }
    if var_parts.is_empty() {
        return Some((Rat::zero(), Expr::int(0), shift));
    }
    let v_expr = if var_parts.len() == 1 {
        var_parts.remove(0)
    } else {
        Expr::add(var_parts)
    };
    let (slope, core) = factor_slope_core(&v_expr)?;
    Some((slope, core, shift))
}

fn flatten_add_expr(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add_expr(x, out)),
        _ => out.push(expr.clone()),
    }
}

fn factor_slope_core(expr: &Expr) -> Option<(Rat, Expr)> {
    let mut factors = Vec::new();
    flatten_mul_expr(expr, &mut factors);
    if factors.len() == 1 {
        return Some(extract_sqrt_sq(&factors[0]));
    }
    let (mut s, mut rest) = (Rat::one(), Vec::new());
    for f in factors {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            s = s.checked_mul(&r).ok()?;
        } else {
            rest.push(f);
        }
    }
    if rest.len() == 1 {
        let (k, norm) = extract_sqrt_sq(&rest[0]);
        Some((s.checked_mul(&k).ok()?, norm))
    } else {
        Some((s, Expr::mul(rest)))
    }
}

fn extract_sqrt_sq(expr: &Expr) -> (Rat, Expr) {
    let Expr::Func(FuncKind::Sqrt, args) = expr else {
        return (Rat::one(), expr.clone());
    };
    let [inner] = args.as_slice() else {
        return (Rat::one(), expr.clone());
    };
    let mut items = Vec::new();
    flatten_mul_expr(inner, &mut items);
    let (mut prod, mut rest) = (Rat::one(), Vec::new());
    for item in items {
        if let Some(r) = eval_const_exp_rat(&item, 0) {
            let Ok(next) = prod.checked_mul(&r) else {
                return (Rat::one(), expr.clone());
            };
            prod = next;
        } else {
            rest.push(item);
        }
    }
    let (n, d) = (
        prod.numer().to_i64().unwrap_or(0),
        prod.denom().to_i64().unwrap_or(1),
    );
    if n == 0 || d != 1 || rest.is_empty() {
        return (Rat::one(), expr.clone());
    }
    let (mut k, mut rem) = (1i64, n.abs());
    for f in 2..=12i64 {
        while rem % (f * f) == 0 {
            rem /= f * f;
            k *= f;
        }
    }
    if k == 1 {
        return (Rat::one(), expr.clone());
    }
    let rem_signed = if n < 0 { -rem } else { rem };
    if rem_signed != 1 {
        rest.insert(0, Expr::int(rem_signed));
    }
    let next_inner = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    (
        Rat::from_i64(k),
        Expr::func(FuncKind::Sqrt, vec![next_inner]),
    )
}

fn parse_one_term(
    term: &Expr,
    scale: Rat,
    var: &SymbolId,
    shared_u: &mut Option<Expr>,
) -> Option<(Rat, PrimeVec)> {
    let (mut coeff, mut u_vec) = (scale, BTreeMap::new());
    let mut factors = Vec::new();
    flatten_mul_expr(term, &mut factors);
    for f in factors {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            coeff = coeff.checked_mul(&r).ok()?;
            continue;
        }
        let (b, e) = match &f {
            Expr::Pow(outer_b, outer_e) => match outer_b.as_ref() {
                Expr::Pow(ib, ie) => (
                    ib.as_ref(),
                    Expr::mul(vec![ie.as_ref().clone(), outer_e.as_ref().clone()]),
                ),
                _ => (outer_b.as_ref(), outer_e.as_ref().clone()),
            },
            _ => return None,
        };
        let bp = const_base_primes(b)?;
        let (slope, u, shift) = split_linear_in_u(&e, var)?;
        if !shift.is_zero() {
            coeff = coeff
                .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &shift)?)?)
                .ok()?;
        }
        if !slope.is_zero() {
            match shared_u {
                Some(prev) if !opaque_diff_is_zero(prev, &u) => return None,
                None => *shared_u = Some(u),
                _ => {}
            }
            add_scaled_vec(&mut u_vec, &bp, &slope)?;
        }
    }
    Some((coeff, u_vec))
}

fn flatten_dist_scaled(expr: &Expr, scale: &Rat, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|item| flatten_dist_scaled(item, scale, out)),
        Expr::Mul(factors) => {
            let (mut r, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for f in factors {
                if let Some(c) = eval_const_exp_rat(f, 0) {
                    r = r.checked_mul(&c).ok()?;
                } else if matches!(f, Expr::Add(_)) && add.is_none() {
                    add = Some(f);
                } else {
                    rest.push(f.clone());
                }
            }
            if let Some(Expr::Add(items)) = add {
                if rest.is_empty() {
                    return items
                        .iter()
                        .try_for_each(|item| flatten_dist_scaled(item, &r, out));
                }
                if items.len() <= 6 {
                    for item in items {
                        let mut prod = rest.clone();
                        prod.push(item.clone());
                        flatten_dist_scaled(&Expr::mul(prod), &r, out)?;
                    }
                    return Some(());
                }
            }
            out.push((scale.clone(), expr.clone()));
            Some(())
        }
        _ => {
            out.push((scale.clone(), expr.clone()));
            Some(())
        }
    }
}

fn parse_poly_terms(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, TermList)> {
    let mut raw = Vec::new();
    flatten_dist_scaled(left, &Rat::one(), &mut raw)?;
    flatten_dist_scaled(right, &Rat::from_i64(-1), &mut raw)?;
    let (mut shared_u, mut terms) = (None, Vec::new());
    for (scale, t) in raw {
        if !matches!(t, Expr::Int(ref v) if v.is_zero()) {
            terms.push(parse_one_term(&t, scale, var, &mut shared_u)?);
        }
    }
    (terms.len() >= 2).then_some((shared_u?, terms))
}

fn verify_poly_subst(
    left: &Expr,
    right: &Expr,
    after_l: &Expr,
    after_r: &Expr,
    var: &SymbolId,
) -> bool {
    let Some((u, terms)) = parse_poly_terms(left, right, var) else {
        return false;
    };
    let Some((poly, unit)) = build_poly(&terms) else {
        return false;
    };
    let Some(roots) = interval_roots::roots_of(&poly) else {
        return false;
    };
    let mut targets = Vec::new();
    for r in roots {
        if r.sign_real().ok() != Some(Ordering::Greater) {
            continue;
        }
        if !r.b().is_zero() {
            return false;
        }
        let Some(k) = rat_prime_vec(r.a()).and_then(|v| vec_ratio(&v, &unit)) else {
            return false;
        };
        if matches!(u, Expr::Func(FuncKind::Sqrt, _)) && k.is_negative() {
            continue;
        }
        if !targets.contains(&k) {
            targets.push(k);
        }
    }
    targets.sort();
    match targets.as_slice() {
        [] => false,
        [k] => eq_matches_zero(
            after_l,
            after_r,
            &Expr::add(vec![u, rat_expr(&k.neg_val())]),
        ),
        _ => {
            let expected = Expr::mul(
                targets
                    .iter()
                    .map(|k| Expr::add(vec![u.clone(), rat_expr(&k.neg_val())]))
                    .collect(),
            );
            eq_matches_zero(after_l, after_r, &expected)
        }
    }
}

fn build_poly(terms: &[(Rat, PrimeVec)]) -> Option<(UniPoly, PrimeVec)> {
    let origin = &terms[0].1;
    let mut diffs = Vec::with_capacity(terms.len());
    for (_, v) in terms {
        let mut d = v.clone();
        add_scaled_vec(&mut d, origin, &Rat::from_i64(-1))?;
        diffs.push(d);
    }
    let raw_unit = diffs.iter().find(|d| !d.is_empty())?.clone();
    let (mut ratios, mut lcm_den) = (Vec::with_capacity(terms.len()), 1i64);
    for d in &diffs {
        let r = vec_ratio(d, &raw_unit)?;
        let den = r.denom().to_i64()?;
        let (mut x, mut y) = (lcm_den.abs(), den.abs());
        while y != 0 {
            (x, y) = (y, x % y);
        }
        lcm_den = (lcm_den / x).checked_mul(den)?;
        ratios.push(r);
    }
    let unit = scale_vec(
        &raw_unit,
        &Rat::new(Int::one(), Int::from_i64(lcm_den)).ok()?,
    )?;
    let (mut min_d, mut max_d, mut entries) = (0i64, 0i64, Vec::with_capacity(terms.len()));
    for ((c, _), r) in terms.iter().zip(ratios) {
        let scaled = r.checked_mul(&Rat::from_i64(lcm_den)).ok()?;
        let d = scaled
            .is_integer()
            .then(|| scaled.numer().to_i64())
            .flatten()?;
        min_d = min_d.min(d);
        max_d = max_d.max(d);
        entries.push((d, c.clone()));
    }
    let span = usize::try_from(max_d - min_d).ok()?;
    if span == 0 || span > MAX_DEGREE {
        return None;
    }
    let mut coeffs = vec![Rat::zero(); span + 1];
    for (d, c) in entries {
        let idx = usize::try_from(d - min_d).ok()?;
        coeffs[idx] = coeffs[idx].checked_add(&c).ok()?;
    }
    Some((UniPoly::from_coeffs(coeffs).ok()?, unit))
}
