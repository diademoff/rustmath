//! Prime-vector affine-line polynomial & homogeneous parsing for exponential equations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    add_scaled_vec, const_base_primes, eval_const_rat, rat_prime_vec, scale_vec,
    try_common_base_nonpoly, vec_ratio, vec_to_const_rat,
};
use super::log_eq_ext::flatten_add;
use super::poly_extract::rat_expr;

const MAX_DEGREE: usize = 4;

pub(super) enum ExpReduction {
    SingleEq(Expr),
    MultiBranches {
        u: Expr,
        targets: Vec<Rat>,
        factored: Expr,
    },
    NoSolution,
}

fn extract_sqrt_square_factor(expr: &Expr) -> (Rat, Expr) {
    let Expr::Func(FuncKind::Sqrt, args) = expr else {
        return (Rat::one(), expr.clone());
    };
    let [inner] = args.as_slice() else {
        return (Rat::one(), expr.clone());
    };
    let Some(Expr::Mul(items)) = canon(inner).ok() else {
        return (Rat::one(), expr.clone());
    };
    let Some(r) = items.first().and_then(eval_const_rat) else {
        return (Rat::one(), expr.clone());
    };
    let (n, d) = (
        r.numer().to_i64().unwrap_or(0),
        r.denom().to_i64().unwrap_or(1),
    );
    if n == 0 || d != 1 {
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
    let mut rest = items[1..].to_vec();
    if rem_signed != 1 {
        rest.insert(0, Expr::int(rem_signed));
    }
    let new_inner = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    (
        Rat::from_i64(k),
        Expr::func(FuncKind::Sqrt, vec![new_inner]),
    )
}

fn split_linear_in_u(exp: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Rat)> {
    let c = canon(exp).ok()?;
    let mut items = Vec::new();
    flatten_add(&c, &mut items);
    let (mut shift, mut var_parts) = (Rat::zero(), Vec::new());
    for item in items {
        if let Some(r) = eval_const_rat(item) {
            shift = shift.checked_add(&r).ok()?;
        } else if item.free_symbols().contains(var) {
            var_parts.push(item.clone());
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
    let (slope, core) = factor_slope_and_core(&v_expr)?;
    Some((slope, canon(&core).ok()?, shift))
}

fn factor_slope_and_core(v_expr: &Expr) -> Option<(Rat, Expr)> {
    let Expr::Mul(factors) = v_expr else {
        return Some(extract_sqrt_square_factor(v_expr));
    };
    let (mut s, mut rest) = (Rat::one(), Vec::new());
    for f in factors {
        if let Some(r) = eval_const_rat(f) {
            s = s.checked_mul(&r).ok()?;
        } else {
            rest.push(f.clone());
        }
    }
    if rest.len() == 1 {
        let (k, norm_u) = extract_sqrt_square_factor(&rest[0]);
        Some((s.checked_mul(&k).ok()?, norm_u))
    } else {
        Some((s, Expr::mul(rest)))
    }
}

fn flatten_scaled_terms(expr: &Expr, scale: &Rat, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|item| flatten_scaled_terms(item, scale, out)),
        Expr::Mul(factors) => {
            let (mut r, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for f in factors {
                if let Some(c) = eval_const_rat(f) {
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
                        .try_for_each(|item| flatten_scaled_terms(item, &r, out));
                }
                if items.len() <= 6 {
                    for item in items {
                        let mut prod = rest.clone();
                        prod.push(item.clone());
                        flatten_scaled_terms(&Expr::mul(prod), &r, out)?;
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

struct PrimeTerm {
    coeff: Rat,
    u_vec: BTreeMap<i64, Rat>,
}

fn flatten_mul_into(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul_into(x, out)),
        _ => out.push(expr.clone()),
    }
}

fn parse_prime_term(
    term: &Expr,
    scale: &Rat,
    var: &SymbolId,
    shared_u: &mut Option<Expr>,
) -> Option<PrimeTerm> {
    let mut coeff = scale.clone();
    let mut u_vec: BTreeMap<i64, Rat> = BTreeMap::new();
    let mut factors = Vec::new();
    flatten_mul_into(term, &mut factors);
    for f in &factors {
        if let Some(r) = eval_const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
            continue;
        }
        let (b, e) = match f {
            Expr::Pow(outer_b, outer_e) => match outer_b.as_ref() {
                Expr::Pow(ib, ie) => (
                    ib.as_ref(),
                    Expr::mul(vec![ie.as_ref().clone(), outer_e.as_ref().clone()]),
                ),
                _ => (outer_b.as_ref(), outer_e.as_ref().clone()),
            },
            _ => return None,
        };
        let b_primes = const_base_primes(b)?;
        let (slope, u, shift) = split_linear_in_u(&e, var)?;
        if !shift.is_zero() {
            coeff = coeff
                .checked_mul(&vec_to_const_rat(&scale_vec(&b_primes, &shift)?)?)
                .ok()?;
        }
        if !slope.is_zero() {
            match shared_u {
                Some(prev) if *prev != u => return None,
                None => *shared_u = Some(u),
                _ => {}
            }
            add_scaled_vec(&mut u_vec, &b_primes, &slope)?;
        }
    }
    Some(PrimeTerm { coeff, u_vec })
}

fn vec_sub(a: &BTreeMap<i64, Rat>, b: &BTreeMap<i64, Rat>) -> Option<BTreeMap<i64, Rat>> {
    let mut out = a.clone();
    add_scaled_vec(&mut out, b, &Rat::from_i64(-1))?;
    Some(out)
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x > 0).then(|| (a / x).checked_mul(b)).flatten()
}

fn build_poly_and_unit(terms: &[PrimeTerm]) -> Option<(UniPoly, BTreeMap<i64, Rat>)> {
    let origin = &terms[0].u_vec;
    let diffs: Vec<_> = terms
        .iter()
        .map(|t| vec_sub(&t.u_vec, origin))
        .collect::<Option<Vec<_>>>()?;
    let raw_unit = diffs.iter().find(|d| !d.is_empty())?.clone();
    let (mut ratios, mut lcm_den) = (Vec::with_capacity(terms.len()), 1i64);
    for d_vec in &diffs {
        let r = vec_ratio(d_vec, &raw_unit)?;
        lcm_den = lcm_i64(lcm_den, r.denom().to_i64()?)?;
        ratios.push(r);
    }
    let unit = scale_vec(
        &raw_unit,
        &Rat::new(Int::one(), Int::from_i64(lcm_den)).ok()?,
    )?;
    let (mut min_d, mut max_d, mut entries) = (0i64, 0i64, Vec::with_capacity(terms.len()));
    for (t, r) in terms.iter().zip(ratios) {
        let scaled = r.checked_mul(&Rat::from_i64(lcm_den)).ok()?;
        let d = scaled
            .is_integer()
            .then(|| scaled.numer().to_i64())
            .flatten()?;
        min_d = min_d.min(d);
        max_d = max_d.max(d);
        entries.push((d, t.coeff.clone()));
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

fn try_exp_poly_subst(left: &Expr, right: &Expr, var: &SymbolId) -> Option<ExpReduction> {
    let mut raw_terms = Vec::new();
    flatten_scaled_terms(left, &Rat::one(), &mut raw_terms)?;
    flatten_scaled_terms(right, &Rat::from_i64(-1), &mut raw_terms)?;
    let (mut shared_u, mut terms) = (None, Vec::new());
    for (s, t) in raw_terms {
        if !matches!(t, Expr::Int(ref v) if v.is_zero()) {
            terms.push(parse_prime_term(&t, &s, var, &mut shared_u)?);
        }
    }
    let u = shared_u?;
    if terms.len() < 2 {
        return None;
    }
    let (poly, unit) = build_poly_and_unit(&terms)?;
    let roots = super::ineq_roots::roots_of(&poly).ok()?;
    let mut targets = Vec::new();
    for r in roots {
        if r.sign_real().ok()? != Ordering::Greater {
            continue;
        }
        if !r.b().is_zero() {
            return None;
        }
        let k = vec_ratio(&rat_prime_vec(r.a())?, &unit)?;
        if matches!(u, Expr::Func(FuncKind::Sqrt, _)) && k.is_negative() {
            continue;
        }
        if !targets.contains(&k) {
            targets.push(k);
        }
    }
    targets.sort();
    match targets.as_slice() {
        [] => Some(ExpReduction::NoSolution),
        [k] => Some(ExpReduction::SingleEq(Expr::rel(RelOp::Eq, u, rat_expr(k)))),
        _ => {
            let factors = targets
                .iter()
                .map(|k| Expr::add(vec![u.clone(), rat_expr(&k.neg_val())]))
                .collect();
            Some(ExpReduction::MultiBranches {
                u,
                targets,
                factored: Expr::rel(RelOp::Eq, Expr::mul(factors), Expr::int(0)),
            })
        }
    }
}

/// Reduces a generalized exponential equation into a simpler algebraic/radical/log equation.
pub(super) fn reduce_exp_equation(
    input: &Expr,
    var: &SymbolId,
) -> Option<(ExpReduction, Vec<Constraint>)> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return None;
    };
    let guards = super::log_eq::powers_logs_guards(input, input, var);
    if let Some(eq) = try_common_base_nonpoly(left, right, var) {
        return Some((ExpReduction::SingleEq(eq), guards));
    }
    Some((try_exp_poly_subst(left, right, var)?, guards))
}
