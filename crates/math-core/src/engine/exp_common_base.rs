//! Prime-factorized common-base reducer for rational-base exponential products,
//! quotients, roots, and nested powers (shared by equation and inequality kernels).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::rational::{RationalForm, extract_rational};

use super::ineq_extra::flip_op;
use super::poly_extract::num_error;

/// Reduces `left op right` of rational-base exponential products/roots/powers into `diff op' 0`.
pub(crate) fn common_base_exp_diff(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(RelOp, RationalForm, Vec<Constraint>)>, Unsupported> {
    let mut map: BTreeMap<i64, Vec<Expr>> = BTreeMap::new();
    let mut guards = Vec::new();
    if !decompose_exp_product(left, &Expr::int(1), &mut map, &mut guards, var)?
        || !decompose_exp_product(right, &Expr::int(-1), &mut map, &mut guards, var)?
    {
        return Ok(None);
    }
    let mut prime_forms: Vec<(i64, RationalForm)> = Vec::new();
    for (p, terms) in map {
        let sum = if terms.len() == 1 {
            terms[0].clone()
        } else {
            Expr::add(terms)
        };
        let Some(form) = extract_rational(&sum, var)? else {
            return Ok(None);
        };
        push_denom_guards(&form, var, &mut guards);
        if !form.numer.is_zero() {
            prime_forms.push((p, form));
        }
    }
    let Some((p0, f0)) = prime_forms.first() else {
        return Ok(None);
    };
    let mut weights: Vec<(i64, Rat)> = vec![(*p0, Rat::one())];
    for (p, fp) in prime_forms.iter().skip(1) {
        let Some(ratio) = rational_const_ratio(fp, f0)? else {
            return Ok(None);
        };
        weights.push((*p, ratio));
    }
    let Some(base_ord) = weighted_prime_order(&weights)? else {
        return Ok(None);
    };
    if base_ord == Ordering::Equal {
        return Ok(None);
    }
    let eff_op = if base_ord == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    Ok(Some((eff_op, f0.clone(), guards)))
}

/// Reduces a rational-base exponential product equation `left = right` or a two-base
/// homogeneous exponential equation `sum c_i * b_i^(u(x)+d_i) = 0` into `diff = 0`.
pub(crate) fn common_base_eq_reduction(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Vec<Constraint>)>, Unsupported> {
    if let Some(res) = two_base_homogeneous_eq(left, right, var)? {
        return Ok(Some(res));
    }
    let (lhs, rhs) = match split_two_term_zero_eq(left, right) {
        Some(pair) => pair,
        None => (left.clone(), right.clone()),
    };
    if let Some((_, diff, guards)) = common_base_exp_diff(RelOp::Eq, &lhs, &rhs, var)? {
        let expr = if diff.denom.degree().is_none_or(|d| d == 0) {
            diff.numer.to_expr(var)
        } else {
            Expr::mul(vec![
                diff.numer.to_expr(var),
                Expr::pow(diff.denom.to_expr(var), Expr::int(-1)),
            ])
        };
        return Ok(Some((Expr::rel(RelOp::Eq, expr, Expr::int(0)), guards)));
    }
    single_prime_general_eq(&lhs, &rhs, var)
}

/// Falls back to direct exponent equating when every factor reduces to a single prime base,
/// allowing non-rational exponents such as `sqrt(x)` or nested exponentials.
fn single_prime_general_eq(
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Vec<Constraint>)>, Unsupported> {
    if super::exp_subst_common::try_common_base_nonpoly(lhs, rhs, var).is_some() {
        return Ok(None);
    }
    let mut map: BTreeMap<i64, Vec<Expr>> = BTreeMap::new();
    let mut guards = Vec::new();
    if !decompose_exp_product(lhs, &Expr::int(1), &mut map, &mut guards, var)?
        || !decompose_exp_product(rhs, &Expr::int(-1), &mut map, &mut guards, var)?
    {
        return Ok(None);
    }
    if map.len() != 1 {
        return Ok(None);
    }
    let Some((_, terms)) = map.into_iter().next() else {
        return Ok(None);
    };
    let raw = if terms.len() == 1 {
        terms[0].clone()
    } else {
        Expr::add(terms)
    };
    let sum = canon(&raw)?;
    if !sum.free_symbols().contains(var) {
        return Ok(None);
    }
    Ok(Some((Expr::rel(RelOp::Eq, sum, Expr::int(0)), guards)))
}

/// Reduces `sum c_i * b_i^(u(x) + d_i) = 0` (2 distinct rational bases, common polynomial `u(x)`)
/// into `u(x) = k` when `(b1/b2)^k = -B/A` for exact rational `k` (or returns `None` otherwise).
fn two_base_homogeneous_eq(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Vec<Constraint>)>, Unsupported> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut groups: Vec<(Rat, Rat)> = Vec::new();
    let mut common_u: Option<crate::poly::unipoly::UniPoly> = None;
    for (sign, term) in terms {
        if matches!(term, Expr::Int(v) if v.is_zero()) {
            continue;
        }
        let Some((base_r, coeff, u_poly)) = parse_poly_exp_term(term, var)? else {
            return Ok(None);
        };
        if let Some(ref existing) = common_u {
            if *existing != u_poly {
                return Ok(None);
            }
        } else {
            common_u = Some(u_poly);
        }
        let sc = if sign < 0 { coeff.neg_val() } else { coeff };
        if let Some(entry) = groups.iter_mut().find(|(b, _)| *b == base_r) {
            entry.1 = entry.1.checked_add(&sc).map_err(num_error)?;
        } else {
            groups.push((base_r, sc));
        }
    }
    groups.retain(|(_, c)| !c.is_zero());
    let (Some(u_poly), [(b1, c1), (b2, c2)]) = (common_u, groups.as_slice()) else {
        return Ok(None);
    };
    let ratio_base = b1.checked_div(b2).map_err(num_error)?;
    let target = c2.neg_val().checked_div(c1).map_err(num_error)?;
    if !ratio_base.is_positive() || ratio_base.is_one() || !target.is_positive() {
        return Ok(None);
    }
    let Some(k) = exact_rat_log(&target, &ratio_base)? else {
        return Ok(None);
    };
    let k_expr = if k.is_integer() {
        Expr::Int(k.numer())
    } else {
        Expr::Rat(k)
    };
    Ok(Some((
        Expr::rel(RelOp::Eq, u_poly.to_expr(var), k_expr),
        Vec::new(),
    )))
}

fn parse_poly_exp_term(
    term: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat, crate::poly::unipoly::UniPoly)>, Unsupported> {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut pow) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            coeff = coeff.checked_mul(&r).map_err(num_error)?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return Ok(None);
        }
    }
    let Some((base, exp)) = pow else {
        return Ok(None);
    };
    let Some(base_r) = crate::canon::eval::as_rat(&canon(base)?) else {
        return Ok(None);
    };
    if !base_r.is_positive() || base_r.is_one() {
        return Ok(None);
    }
    let Some(poly) = crate::poly::unipoly::UniPoly::from_expr(exp, var)? else {
        return Ok(None);
    };
    let Some(deg) = poly.degree() else {
        return Ok(None);
    };
    if !(1..=2).contains(&deg) {
        return Ok(None);
    }
    let shift = poly.coeff(0);
    if !shift.is_zero() {
        let Some(si) = shift.is_integer().then(|| shift.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        let Some(si32) = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16) else {
            return Ok(None);
        };
        coeff = coeff
            .checked_mul(&base_r.checked_pow(si32).map_err(num_error)?)
            .map_err(num_error)?;
    }
    let mut coeffs = vec![Rat::zero()];
    for k in 1..=deg {
        coeffs.push(poly.coeff(k));
    }
    let u_poly = crate::poly::unipoly::UniPoly::from_coeffs(coeffs)?;
    Ok(Some((base_r, coeff, u_poly)))
}

fn exact_rat_log(target: &Rat, base: &Rat) -> Result<Option<Rat>, Unsupported> {
    let mut t_map: BTreeMap<i64, i64> = BTreeMap::new();
    let mut b_map: BTreeMap<i64, i64> = BTreeMap::new();
    if !fill_prime_map(target, &mut t_map) || !fill_prime_map(base, &mut b_map) {
        return Ok(None);
    }
    let Some((&p0, &b0)) = b_map.iter().next() else {
        return Ok(None);
    };
    let t0 = *t_map.get(&p0).unwrap_or(&0);
    let ratio = Rat::new(Int::from_i64(t0), Int::from_i64(b0)).map_err(num_error)?;
    for p in b_map.keys().chain(t_map.keys()) {
        let bp = Rat::from_i64(*b_map.get(p).unwrap_or(&0));
        let tp = Rat::from_i64(*t_map.get(p).unwrap_or(&0));
        if bp.checked_mul(&ratio).map_err(num_error)? != tp {
            return Ok(None);
        }
    }
    Ok(Some(ratio))
}

fn fill_prime_map(r: &Rat, out: &mut BTreeMap<i64, i64>) -> bool {
    let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) else {
        return false;
    };
    if n <= 0 || d <= 0 || n > 10_000_000 || d > 10_000_000 {
        return false;
    }
    for (p, e) in factor_int(n) {
        *out.entry(p).or_insert(0) += e;
    }
    for (p, e) in factor_int(d) {
        *out.entry(p).or_insert(0) -= e;
    }
    out.retain(|_, v| *v != 0);
    true
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}

fn split_two_term_zero_eq(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    let sum = if matches!(right, Expr::Int(v) if v.is_zero()) {
        left
    } else if matches!(left, Expr::Int(v) if v.is_zero()) {
        right
    } else {
        return None;
    };
    let Expr::Add(items) = sum else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    if has_neg_coeff(a) && !has_neg_coeff(b) {
        let pos_a = canon(&Expr::mul(vec![Expr::int(-1), a.clone()])).ok()?;
        Some((b.clone(), pos_a))
    } else {
        let neg_b = canon(&Expr::mul(vec![Expr::int(-1), b.clone()])).ok()?;
        Some((a.clone(), neg_b))
    }
}

fn has_neg_coeff(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => v.is_negative(),
        Expr::Rat(r) => r.is_negative(),
        Expr::Mul(items) => items.iter().filter(|i| has_neg_coeff(i)).count() % 2 == 1,
        _ => false,
    }
}

fn decompose_exp_product(
    expr: &Expr,
    scale: &Expr,
    out: &mut BTreeMap<i64, Vec<Expr>>,
    guards: &mut Vec<Constraint>,
    var: &SymbolId,
) -> Result<bool, Unsupported> {
    if let Some(r) = crate::canon::eval::as_rat(&canon(expr).unwrap_or_else(|_| expr.clone())) {
        if !r.is_positive() {
            return Ok(false);
        }
        return add_rat_primes(&r, scale, out);
    }
    match expr {
        Expr::Mul(items) => {
            for item in items {
                if !decompose_exp_product(item, scale, out, guards, var)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Expr::Pow(base, exp) => {
            if let Some(form) = extract_rational(exp, var)? {
                push_denom_guards(&form, var, guards);
            }
            let next_scale = Expr::mul(vec![scale.clone(), exp.as_ref().clone()]);
            decompose_exp_product(base, &next_scale, out, guards, var)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).map_err(num_error)?;
            let next_scale = Expr::mul(vec![scale.clone(), Expr::Rat(half)]);
            decompose_exp_product(&args[0], &next_scale, out, guards, var)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Some(n) = crate::canon::eval::as_rat(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=12).contains(&n))
            else {
                return Ok(false);
            };
            let inv = Rat::new(Int::from_i64(1), Int::from_i64(n)).map_err(num_error)?;
            let next_scale = Expr::mul(vec![scale.clone(), Expr::Rat(inv)]);
            decompose_exp_product(&args[1], &next_scale, out, guards, var)
        }
        _ => Ok(false),
    }
}

fn add_rat_primes(
    r: &Rat,
    scale: &Expr,
    out: &mut BTreeMap<i64, Vec<Expr>>,
) -> Result<bool, Unsupported> {
    let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) else {
        return Ok(false);
    };
    if n <= 0 || d <= 0 || n > 10_000_000 || d > 10_000_000 {
        return Ok(false);
    }
    for (p, e) in factor_int(n) {
        out.entry(p)
            .or_default()
            .push(Expr::mul(vec![Expr::int(e), scale.clone()]));
    }
    for (p, e) in factor_int(d) {
        out.entry(p)
            .or_default()
            .push(Expr::mul(vec![Expr::int(-e), scale.clone()]));
    }
    Ok(true)
}

fn factor_int(mut n: i64) -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    let mut p = 2_i64;
    while p * p <= n {
        if n % p == 0 {
            let mut e = 0;
            while n % p == 0 {
                n /= p;
                e += 1;
            }
            out.push((p, e));
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

fn rational_const_ratio(a: &RationalForm, b: &RationalForm) -> Result<Option<Rat>, Unsupported> {
    let lhs = a.numer.checked_mul(&b.denom)?;
    let rhs = b.numer.checked_mul(&a.denom)?;
    if lhs.degree() != rhs.degree() {
        return Ok(None);
    }
    let Some(deg) = rhs.degree() else {
        return Ok(None);
    };
    let ratio = lhs
        .coeff(deg)
        .checked_div(&rhs.coeff(deg))
        .map_err(num_error)?;
    for k in 0..=deg {
        if lhs.coeff(k) != rhs.coeff(k).checked_mul(&ratio).map_err(num_error)? {
            return Ok(None);
        }
    }
    Ok(Some(ratio))
}

fn weighted_prime_order(weights: &[(i64, Rat)]) -> Result<Option<Ordering>, Unsupported> {
    let mut lcm: i64 = 1;
    for (_, w) in weights {
        let Some(d) = w.denom().to_i64() else {
            return Ok(None);
        };
        lcm = lcm.checked_mul(d / gcd_i64(lcm, d)).unwrap_or(0);
        if lcm == 0 || lcm > 24 {
            return Ok(None);
        }
    }
    let mut prod = Rat::one();
    for &(p, ref w) in weights {
        let scaled = w.checked_mul(&Rat::from_i64(lcm)).map_err(num_error)?;
        let Some(exp) = scaled
            .is_integer()
            .then(|| scaled.numer().to_i64())
            .flatten()
            .and_then(|v| i32::try_from(v).ok())
            .filter(|v| v.unsigned_abs() <= 32)
        else {
            return Ok(None);
        };
        let pow = Rat::from_i64(p).checked_pow(exp).map_err(num_error)?;
        prod = prod.checked_mul(&pow).map_err(num_error)?;
    }
    Ok(Some(prod.cmp(&Rat::one())))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

pub(super) fn push_denom_guards(form: &RationalForm, var: &SymbolId, guards: &mut Vec<Constraint>) {
    for g in &form.guards {
        let c = Constraint::non_zero(g.clone());
        if !guards.contains(&c) {
            guards.push(c);
        }
    }
    if form.denom.degree().is_some_and(|d| d >= 1) {
        let c = Constraint::non_zero(form.denom.to_expr(var));
        if !guards.contains(&c) {
            guards.push(c);
        }
    }
}
