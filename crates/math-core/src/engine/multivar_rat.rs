//! Sparse multivariate polynomial and rational expression simplification.
//!
//! Handles arbitrary-variable polynomial expansion, high-degree monomial power
//! reduction, and exact multivariate rational cancellation (content, common
//! monomials, exact multivariate division, difference of squares/cubes, and
//! subexpression factor hints). Every rewrite preserves domain guards and is
//! independently checked by `verify`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_int, as_rat, to_unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::{Monomial, MultiPoly};

const MAX_MONOMIAL_EXP: u32 = 128;
const MAX_POLY_POW: u32 = 12;
const MAX_TERMS: usize = 256;

/// True when `expr` contains nested/product symbolic powers that `canon_expand` leaves unexpanded.
pub(crate) fn needs_algebraic_expand(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            let nested = matches!(base.as_ref(), Expr::Pow(_, _) | Expr::Mul(_))
                && !base.free_symbols().is_empty()
                && as_int(exp).is_some();
            nested || needs_algebraic_expand(base) || needs_algebraic_expand(exp)
        }
        Expr::Add(items) | Expr::Mul(items) => items.iter().any(needs_algebraic_expand),
        _ => false,
    }
}

/// True when `expr` is built purely from rationals, symbols, `+`, `*`, and bounded integer powers.
pub(crate) fn is_pure_algebraic_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(is_pure_algebraic_expr),
        Expr::Pow(base, exp) => {
            as_int(exp)
                .and_then(Int::to_i64)
                .is_some_and(|n| n.unsigned_abs() <= u64::from(MAX_MONOMIAL_EXP))
                && is_pure_algebraic_expr(base)
        }
        _ => false,
    }
}

/// True when `expr` contains a negative integer power of a symbolic base.
pub(crate) fn has_symbolic_denom(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            let neg = as_rat(exp).is_some_and(|r| r.is_negative());
            (neg && !base.free_symbols().is_empty())
                || has_symbolic_denom(base)
                || has_symbolic_denom(exp)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().any(has_symbolic_denom)
        }
        _ => false,
    }
}

/// Collects `base != 0` guards for every negative-power symbolic denominator in `expr`.
pub(crate) fn collect_denom_guards(expr: &Expr) -> Vec<Constraint> {
    let mut guards = Vec::new();
    collect_denoms(expr, &mut guards);
    guards
}

fn collect_denoms(expr: &Expr, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(base, exp) => {
            if !base.free_symbols().is_empty() && as_rat(exp).is_some_and(|r| r.is_negative()) {
                let norm = canon(base).unwrap_or_else(|_| base.as_ref().clone());
                let guard = Constraint::non_zero(norm);
                if !out.contains(&guard) {
                    out.push(guard);
                }
            }
            collect_denoms(base, out);
            collect_denoms(exp, out);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_denoms(item, out);
            }
        }
        _ => {}
    }
}

/// Simplifies a pure multivariate/high-degree algebraic or rational expression.
pub(crate) fn simplify(expr: &Expr) -> Result<Option<(Expr, Vec<Constraint>)>, Unsupported> {
    if !is_pure_algebraic_expr(expr) {
        return Ok(None);
    }
    let Some((num, den)) = to_fraction(expr, 0)? else {
        return Ok(None);
    };
    if den.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    let guards = collect_denom_guards(expr);
    if num.is_zero() {
        return Ok(Some((Expr::int(0), guards)));
    }
    let (num, den) = reduce_fraction(num, den, expr)?;
    let num_expr = num.to_expr();
    let combined = if den == MultiPoly::one() {
        num_expr
    } else {
        Expr::mul(vec![num_expr, Expr::pow(den.to_expr(), Expr::int(-1))])
    };
    let after = canon(&combined)?;
    Ok(Some((after, guards)))
}

fn to_fraction(expr: &Expr, depth: usize) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    if depth > 48 {
        return Ok(None);
    }
    match expr {
        Expr::Int(v) => Ok(Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        ))),
        Expr::Rat(r) => Ok(Some((MultiPoly::constant(r.clone()), MultiPoly::one()))),
        Expr::Symbol(s) => Ok(Some((MultiPoly::var(s.clone()), MultiPoly::one()))),
        Expr::Add(items) => add_fractions(items, depth + 1),
        Expr::Mul(items) => mul_fractions(items, depth + 1),
        Expr::Pow(base, exp) => pow_fraction(base, exp, depth + 1),
        _ => Ok(None),
    }
}

fn add_fractions(
    items: &[Expr],
    depth: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let (mut num, mut den) = (MultiPoly::zero(), MultiPoly::one());
    for item in items {
        let Some((n, d)) = to_fraction(item, depth)? else {
            return Ok(None);
        };
        if d == den {
            num = num.checked_add(&n)?;
        } else if let Some(q) = den.exact_div(&d)? {
            num = num.checked_add(&n.checked_mul(&q)?)?;
        } else if let Some(q) = d.exact_div(&den)? {
            num = num.checked_mul(&q)?.checked_add(&n)?;
            den = d;
        } else {
            num = num.checked_mul(&d)?.checked_add(&n.checked_mul(&den)?)?;
            den = den.checked_mul(&d)?;
        }
        if num.terms().len() > MAX_TERMS || den.terms().len() > MAX_TERMS {
            return Ok(None);
        }
    }
    Ok(Some((num, den)))
}

fn mul_fractions(
    items: &[Expr],
    depth: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let (mut num, mut den) = (MultiPoly::one(), MultiPoly::one());
    for item in items {
        let Some((n, d)) = to_fraction(item, depth)? else {
            return Ok(None);
        };
        (num, den) = (num.checked_mul(&n)?, den.checked_mul(&d)?);
        if num.terms().len() > MAX_TERMS || den.terms().len() > MAX_TERMS {
            return Ok(None);
        }
    }
    Ok(Some((num, den)))
}

fn pow_fraction(
    base: &Expr,
    exp: &Expr,
    depth: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let Some(n) = as_int(exp).and_then(Int::to_i64) else {
        return Ok(None);
    };
    let abs = u32::try_from(n.unsigned_abs()).ok();
    let Some(abs) = abs.filter(|&k| k <= MAX_MONOMIAL_EXP) else {
        return Ok(None);
    };
    let Some((num, den)) = to_fraction(base, depth)? else {
        return Ok(None);
    };
    if n == 0 {
        return Ok((!num.is_zero()).then_some((MultiPoly::one(), MultiPoly::one())));
    }
    let (b_num, b_den) = if n > 0 { (num, den) } else { (den, num) };
    if b_den.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    if (b_num.terms().len() > 1 || b_den.terms().len() > 1) && abs > MAX_POLY_POW {
        return Ok(None);
    }
    let p_num = checked_pow_capped(&b_num, abs)?;
    let p_den = checked_pow_capped(&b_den, abs)?;
    Ok(p_num.zip(p_den))
}

fn checked_pow_capped(poly: &MultiPoly, exp: u32) -> Result<Option<MultiPoly>, Unsupported> {
    let (mut res, mut base, mut p) = (MultiPoly::one(), poly.clone(), exp);
    while p > 0 {
        if p & 1 == 1 {
            res = res.checked_mul(&base)?;
            if res.terms().len() > MAX_TERMS {
                return Ok(None);
            }
        }
        p >>= 1;
        if p > 0 {
            base = base.checked_mul(&base)?;
            if base.terms().len() > MAX_TERMS {
                return Ok(None);
            }
        }
    }
    Ok(Some(res))
}

fn reduce_fraction(
    mut num: MultiPoly,
    mut den: MultiPoly,
    source: &Expr,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    (num, den) = cancel_monomial_and_content(num, den)?;
    if den.as_constant().is_some() {
        return normalize_unit_den(num, den);
    }
    if let Some(q) = num.exact_div(&den)? {
        return Ok((q, MultiPoly::one()));
    }
    if let Some(q) = den.exact_div(&num)? {
        return cancel_monomial_and_content(MultiPoly::one(), q);
    }
    let mut candidates = Vec::new();
    collect_poly_hints(source, &mut candidates);
    push_binomial_factors(&den, &mut candidates);
    push_binomial_factors(&num, &mut candidates);
    for poly in [&num, &den] {
        if poly.terms().len() <= 4 {
            candidates.push(primitive_poly(poly)?);
        }
    }
    for factor in candidates {
        if factor.terms().len() < 2 {
            continue;
        }
        while let (Some(qn), Some(qd)) = (num.exact_div(&factor)?, den.exact_div(&factor)?) {
            (num, den) = (qn, qd);
        }
    }
    cancel_monomial_and_content(num, den)
}

fn normalize_unit_den(
    num: MultiPoly,
    den: MultiPoly,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    match den.as_constant().filter(|c| !c.is_zero()) {
        Some(c) => Ok((
            num.checked_scale(&c.checked_recip().map_err(to_unsupported)?)?,
            MultiPoly::one(),
        )),
        None => Ok((num, den)),
    }
}

fn cancel_monomial_and_content(
    num: MultiPoly,
    den: MultiPoly,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    let common = common_monomial(&num, &den);
    let (num, den) = clear_rational_denoms(
        divide_monomial(&num, &common)?,
        divide_monomial(&den, &common)?,
    )?;
    if den.as_constant().is_some() {
        return normalize_unit_den(num, den);
    }
    if den
        .graded_leading_term()
        .is_some_and(|(_, l)| l.is_negative())
    {
        return Ok((num.checked_neg()?, den.checked_neg()?));
    }
    Ok((num, den))
}

fn clear_rational_denoms(
    num: MultiPoly,
    den: MultiPoly,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    let mut lcm_den = Int::one();
    for c in num.terms().values().chain(den.terms().values()) {
        let d = c.denom();
        let g = lcm_den.gcd(&d);
        if let Some(red) = lcm_den.checked_div_exact(&g).map_err(to_unsupported)? {
            lcm_den = red.checked_mul(&d).map_err(to_unsupported)?;
        }
    }
    let scale = Rat::from_int(lcm_den);
    let num = num.checked_scale(&scale)?;
    let den = den.checked_scale(&scale)?;
    let mut g = Int::zero();
    for c in num.terms().values().chain(den.terms().values()) {
        let n = c.numer().abs();
        g = if g.is_zero() { n } else { g.gcd(&n) };
    }
    if g.is_zero() || g.is_one() {
        return Ok((num, den));
    }
    let inv = Rat::new(Int::one(), g).map_err(to_unsupported)?;
    Ok((num.checked_scale(&inv)?, den.checked_scale(&inv)?))
}

fn common_monomial(a: &MultiPoly, b: &MultiPoly) -> Monomial {
    let mut iter = a.terms().keys().chain(b.terms().keys());
    let Some(first) = iter.next() else {
        return Monomial::new();
    };
    let mut common = first.clone();
    for mon in iter {
        common.retain(|var, exp| {
            if let Some(&other) = mon.get(var) {
                *exp = (*exp).min(other);
                *exp > 0
            } else {
                false
            }
        });
        if common.is_empty() {
            break;
        }
    }
    common
}

fn divide_monomial(poly: &MultiPoly, common: &Monomial) -> Result<MultiPoly, Unsupported> {
    if common.is_empty() {
        return Ok(poly.clone());
    }
    let mut terms = BTreeMap::new();
    for (mon, coeff) in poly.terms() {
        let mut next = mon.clone();
        for (var, &sub) in common {
            if let Some(exp) = next.get_mut(var) {
                *exp = exp.saturating_sub(sub);
                if *exp == 0 {
                    next.remove(var);
                }
            }
        }
        terms.insert(next, coeff.clone());
    }
    MultiPoly::from_terms(terms)
}

fn primitive_poly(poly: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    let common = common_monomial(poly, poly);
    let stripped = divide_monomial(poly, &common)?;
    let (scaled, _) = clear_rational_denoms(stripped, MultiPoly::one())?;
    Ok(scaled)
}

fn collect_poly_hints(expr: &Expr, out: &mut Vec<MultiPoly>) {
    match expr {
        Expr::Add(_) => {
            if let Ok(Some((n, d))) = to_fraction(expr, 0)
                && d == MultiPoly::one()
                && n.terms().len() >= 2
                && let Ok(p) = primitive_poly(&n)
            {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
        Expr::Mul(items) => {
            for item in items {
                collect_poly_hints(item, out);
            }
        }
        Expr::Pow(base, _) => collect_poly_hints(base, out),
        _ => {}
    }
}

fn push_binomial_factors(poly: &MultiPoly, out: &mut Vec<MultiPoly>) {
    if poly.terms().len() != 2 {
        return;
    }
    let mut iter = poly.terms().iter();
    let (Some((m1, c1)), Some((m2, c2))) = (iter.next(), iter.next()) else {
        return;
    };
    if c1.is_positive() != c2.is_positive()
        && let (Some(r1), Some(r2)) = (
            abs_rat(c1).checked_exact_sqrt().ok().flatten(),
            abs_rat(c2).checked_exact_sqrt().ok().flatten(),
        )
        && let (Some(h1), Some(h2)) = (div_monomial_exp(m1, 2), div_monomial_exp(m2, 2))
    {
        for sign in [Rat::one(), Rat::from_i64(-1)] {
            if let Ok(s2) = r2.checked_mul(&sign)
                && let Ok(f) = MultiPoly::from_terms(BTreeMap::from([
                    (h1.clone(), r1.clone()),
                    (h2.clone(), s2),
                ]))
                && let Ok(p) = primitive_poly(&f)
                && !out.contains(&p)
            {
                out.push(p);
            }
        }
    }
}

fn abs_rat(r: &Rat) -> Rat {
    if r.is_negative() {
        r.neg_val()
    } else {
        r.clone()
    }
}

fn div_monomial_exp(mon: &Monomial, k: u32) -> Option<Monomial> {
    mon.iter()
        .map(|(v, &e)| e.is_multiple_of(k).then(|| (v.clone(), e / k)))
        .collect()
}
