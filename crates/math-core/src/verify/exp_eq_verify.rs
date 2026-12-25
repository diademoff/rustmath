//! Independent TCB verification for common-base exponential product equations
//! and two-base homogeneous exponential equations.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, FuncKind, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::domain_filter::rel_parts;
use super::exp_common_verify::{
    common_base_exp, common_base_single_prime, factor_int, flatten_signed,
};
use super::{calc_deriv_equiv, eval, exact_eval, rational_eval};

/// Verifies an `ExpSameBase` reduction for common-base products or two-base homogeneous equations.
pub(crate) fn check_exp_same_base(
    left: &Expr,
    right: &Expr,
    after: &Expr,
) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, after_l, after_r)) = rel_parts(after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut syms = left.free_symbols();
    syms.extend(right.free_symbols());
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Some((u_expr, k_expr)) = two_base_expected(left, right, &var)
        && rational_eval::numerators_equal((&u_expr, &k_expr), (after_l, after_r))
    {
        return None;
    }
    let (lhs, rhs) = match split_two_term_zero(left, right) {
        Some(pair) => pair,
        None => (left.clone(), right.clone()),
    };
    if let Some((_, (num, den), _)) = common_base_exp(&lhs, &rhs, &var) {
        let diff_expr = if den.degree().is_none_or(|d| d == 0) {
            num.to_expr(&var)
        } else {
            Expr::mul(vec![
                num.to_expr(&var),
                Expr::pow(den.to_expr(&var), Expr::int(-1)),
            ])
        };
        if rational_eval::numerators_equal((&diff_expr, &Expr::int(0)), (after_l, after_r)) {
            return None;
        }
    }
    if let Some(raw_sum) = common_base_single_prime(&lhs, &rhs, &var) {
        let after_diff = Expr::add(vec![
            after_l.clone(),
            Expr::mul(vec![Expr::int(-1), after_r.clone()]),
        ]);
        if eval::eval_diff_is_zero(&raw_sum, &after_diff)
            || calc_deriv_equiv::equivalent_in_domain(&raw_sum, &after_diff, &Domain::real())
        {
            return None;
        }
    }
    super::exp_subst_verify::check_exp_subst_step(left, right, after_l, after_r, &var)
}

/// Proves substituted constant exponential product equality `left == right` (or `A - B == 0`)
/// by comparing exact prime-exponent maps `BTreeMap<i64, QuadSurd>`.
pub(crate) fn substituted_exp_zero(left: &Expr, right: &Expr) -> bool {
    if prime_product_equal(left, right) {
        return true;
    }
    if let Some((a, b)) = split_two_term_zero(left, right)
        && prime_product_equal(&a, &b)
    {
        return true;
    }
    false
}

fn prime_product_equal(left: &Expr, right: &Expr) -> bool {
    let one = QuadSurd::from_rat(&Rat::one());
    let (mut ml, mut mr) = (BTreeMap::new(), BTreeMap::new());
    if !const_prime_exponents(left, &one, &mut ml) || !const_prime_exponents(right, &one, &mut mr) {
        return false;
    }
    ml.retain(|_, v| !v.is_zero());
    mr.retain(|_, v| !v.is_zero());
    ml == mr
}

fn const_prime_exponents(expr: &Expr, scale: &QuadSurd, out: &mut BTreeMap<i64, QuadSurd>) -> bool {
    if let Some(r) = exact_eval::constant_rational(expr) {
        return r.is_positive() && add_const_primes(&r, scale, out);
    }
    match expr {
        Expr::Mul(items) => items.iter().all(|i| const_prime_exponents(i, scale, out)),
        Expr::Pow(base, exp) => {
            let Some(e) = exact_eval::constant_expr_value(exp) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&e) else {
                return false;
            };
            const_prime_exponents(base, &next, out)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2)) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&QuadSurd::from_rat(&half)) else {
                return false;
            };
            const_prime_exponents(&args[0], &next, out)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Some(n) = exact_eval::constant_rational(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=12).contains(&n))
            else {
                return false;
            };
            let Ok(inv) = Rat::new(Int::from_i64(1), Int::from_i64(n)) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&QuadSurd::from_rat(&inv)) else {
                return false;
            };
            const_prime_exponents(&args[1], &next, out)
        }
        _ => false,
    }
}

fn add_const_primes(r: &Rat, scale: &QuadSurd, out: &mut BTreeMap<i64, QuadSurd>) -> bool {
    let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) else {
        return false;
    };
    if n <= 0 || d <= 0 || n > 10_000_000 || d > 10_000_000 {
        return false;
    }
    for (p, e) in factor_int(n) {
        let Ok(delta) = scale.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(e))) else {
            return false;
        };
        let cur = out
            .entry(p)
            .or_insert_with(|| QuadSurd::from_rat(&Rat::zero()));
        let Ok(next) = cur.checked_add(&delta) else {
            return false;
        };
        *cur = next;
    }
    for (p, e) in factor_int(d) {
        let Ok(delta) = scale.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-e))) else {
            return false;
        };
        let cur = out
            .entry(p)
            .or_insert_with(|| QuadSurd::from_rat(&Rat::zero()));
        let Ok(next) = cur.checked_add(&delta) else {
            return false;
        };
        *cur = next;
    }
    true
}

fn two_base_expected(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut groups: Vec<(Rat, Rat)> = Vec::new();
    let mut common_u: Option<UniPoly> = None;
    for (sign, term) in terms {
        if matches!(term, Expr::Int(v) if v.is_zero()) {
            continue;
        }
        let (base_r, coeff, u_poly) = parse_poly_exp(term, var)?;
        if let Some(ref existing) = common_u {
            if *existing != u_poly {
                return None;
            }
        } else {
            common_u = Some(u_poly);
        }
        let sc = if sign < 0 { coeff.neg_val() } else { coeff };
        if let Some(entry) = groups.iter_mut().find(|(b, _)| *b == base_r) {
            entry.1 = entry.1.checked_add(&sc).ok()?;
        } else {
            groups.push((base_r, sc));
        }
    }
    groups.retain(|(_, c)| !c.is_zero());
    let (Some(u_poly), [(b1, c1), (b2, c2)]) = (common_u, groups.as_slice()) else {
        return None;
    };
    let ratio_base = b1.checked_div(b2).ok()?;
    let target = c2.neg_val().checked_div(c1).ok()?;
    if !ratio_base.is_positive() || ratio_base.is_one() || !target.is_positive() {
        return None;
    }
    let k = exact_rat_log(&target, &ratio_base)?;
    let k_expr = if k.is_integer() {
        Expr::Int(k.numer())
    } else {
        Expr::Rat(k)
    };
    Some((u_poly.to_expr(var), k_expr))
}

fn parse_poly_exp(term: &Expr, var: &SymbolId) -> Option<(Rat, Rat, UniPoly)> {
    let items = match term {
        Expr::Mul(v) => v.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut pow) = (Rat::one(), None);
    for f in items {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return None;
        }
    }
    let (base, exp) = pow?;
    let base_r = exact_eval::constant_rational(base)?;
    if !base_r.is_positive() || base_r.is_one() {
        return None;
    }
    let poly = UniPoly::from_expr(exp, var).ok()??;
    let deg = poly.degree()?;
    if !(1..=2).contains(&deg) {
        return None;
    }
    let shift = poly.coeff(0);
    if !shift.is_zero() {
        let si = shift
            .is_integer()
            .then(|| shift.numer().to_i64())
            .flatten()?;
        let si32 = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16)?;
        coeff = coeff.checked_mul(&base_r.checked_pow(si32).ok()?).ok()?;
    }
    let mut coeffs = vec![Rat::zero()];
    for k in 1..=deg {
        coeffs.push(poly.coeff(k));
    }
    Some((base_r, coeff, UniPoly::from_coeffs(coeffs).ok()?))
}

fn split_two_term_zero(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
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
    if is_neg_term(a) && !is_neg_term(b) {
        Some((b.clone(), strip_neg(a)))
    } else {
        Some((a.clone(), strip_neg(b)))
    }
}

fn is_neg_term(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => v.is_negative(),
        Expr::Rat(r) => r.is_negative(),
        Expr::Mul(items) => items.iter().filter(|i| is_neg_term(i)).count() % 2 == 1,
        _ => false,
    }
}

fn strip_neg(expr: &Expr) -> Expr {
    if let Expr::Mul(items) = expr
        && let Some((first, rest)) = items.split_first()
        && matches!(first, Expr::Int(v) if v.to_i64() == Some(-1))
    {
        return match rest.len() {
            0 => Expr::int(1),
            1 => rest[0].clone(),
            _ => Expr::mul(rest.to_vec()),
        };
    }
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn exact_rat_log(target: &Rat, base: &Rat) -> Option<Rat> {
    let (mut tm, mut bm) = (BTreeMap::new(), BTreeMap::new());
    let one = QuadSurd::from_rat(&Rat::one());
    let zero = || QuadSurd::from_rat(&Rat::zero());
    if !add_const_primes(target, &one, &mut tm) || !add_const_primes(base, &one, &mut bm) {
        return None;
    }
    tm.retain(|_, v| !v.is_zero());
    bm.retain(|_, v| !v.is_zero());
    let (&p0, b0) = bm.iter().next()?;
    let t0 = tm.get(&p0).cloned().unwrap_or_else(zero);
    let ratio = t0.checked_div(b0).ok()?;
    for p in bm.keys().chain(tm.keys()) {
        let bp = bm.get(p).cloned().unwrap_or_else(zero);
        let tp = tm.get(p).cloned().unwrap_or_else(zero);
        if bp.checked_mul(&ratio).ok()? != tp {
            return None;
        }
    }
    ratio.b().is_zero().then(|| ratio.a().clone())
}
