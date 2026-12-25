//! Exact integer roots of constant radicands.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

/// Simplifies constant non-negative `sqrt(q)` subexpressions into canonical
/// `a * sqrt(d)` surds while leaving symbolic and negative radicands untouched.
pub(crate) fn normalize_const_sqrts(expr: &Expr) -> Expr {
    normalize_const_sqrts_at(expr, 0)
}

fn normalize_const_sqrts_at(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Some(value) = const_nonneg_rat(&args[0])
                && let Ok(surd) = QuadSurd::from_sqrt_rat(&value)
            {
                return surd.to_expr();
            }
            Expr::func(
                FuncKind::Sqrt,
                vec![normalize_const_sqrts_at(&args[0], next)],
            )
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| normalize_const_sqrts_at(i, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| normalize_const_sqrts_at(i, next))
                .collect(),
        ),
        Expr::Pow(base, exp) => Expr::pow(
            normalize_const_sqrts_at(base, next),
            normalize_const_sqrts_at(exp, next),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|a| normalize_const_sqrts_at(a, next))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn const_nonneg_rat(expr: &Expr) -> Option<Rat> {
    let val = match expr {
        Expr::Int(v) => Rat::from_int(v.clone()),
        Expr::Rat(v) => v.clone(),
        _ => {
            let surd = QuadSurd::try_from_expr(expr).ok().flatten()?;
            if !surd.b().is_zero() {
                return None;
            }
            surd.a().clone()
        }
    };
    (!val.is_negative()).then_some(val)
}

/// Reduces `root(degree, radicand)` when the radicand has an exact integer root.
pub(crate) fn root_reduction(args: &[Expr]) -> Option<Expr> {
    let [degree, radicand] = args else {
        return None;
    };
    let degree = u32::try_from(as_i64(degree)?).ok()?;
    if let Expr::Pow(base, exponent) = radicand
        && degree > 1
        && as_i64(exponent) == Some(i64::from(degree))
        && !contains_imaginary(base)
    {
        return Some(if degree.is_multiple_of(2) {
            Expr::func(FuncKind::Abs, vec![base.as_ref().clone()])
        } else {
            base.as_ref().clone()
        });
    }
    if let Some(value) = radicand_value(radicand) {
        return exact_i64_root(value, degree).map(Expr::int);
    }
    literal_rat(radicand)
        .and_then(|r| exact_rat_root(&r, degree))
        .map(|r| {
            if r.is_integer() {
                Expr::Int(r.numer())
            } else {
                Expr::Rat(r)
            }
        })
}

/// Reduces `sqrt(u^(2k))`, `sqrt(prod)` and perfect-square polynomial radicands.
pub(crate) fn sqrt_reduction(args: &[Expr]) -> Option<Expr> {
    let [radicand] = args else {
        return None;
    };
    if let Some(rooted) = square_root_of_power(radicand) {
        return Some(rooted);
    }
    if let Some(base) = perfect_square_base(radicand) {
        return Some(Expr::func(FuncKind::Abs, vec![base]));
    }
    let Expr::Mul(factors) = radicand else {
        return None;
    };
    sqrt_of_product(factors)
}

/// `sqrt(u^(2k)) = |u|^k`, matching the canonical rewrite independently.
fn square_root_of_power(radicand: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exponent) = radicand else {
        return None;
    };
    if contains_imaginary(base) {
        return None;
    }
    let power = as_i64(exponent).filter(|n| *n >= 2 && *n % 2 == 0)? / 2;
    let rooted = if power == 1 {
        base.as_ref().clone()
    } else {
        Expr::pow(base.as_ref().clone(), Expr::int(power))
    };
    if power % 2 == 0 || positive_constant(base) {
        Some(rooted)
    } else {
        Some(Expr::func(FuncKind::Abs, vec![rooted]))
    }
}

fn flatten_mul_factors<'a>(factors: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for factor in factors {
        if let Expr::Mul(inner) = factor {
            flatten_mul_factors(inner, out);
        } else {
            out.push(factor);
        }
    }
}

fn collect_product_powers(
    factors: &[Expr],
    outside: &mut Vec<Expr>,
    inside: &mut Vec<Expr>,
) -> Option<(Rat, bool)> {
    let mut flat = Vec::new();
    flatten_mul_factors(factors, &mut flat);
    let mut powers = std::collections::BTreeMap::<Expr, i64>::new();
    let mut const_prod = Rat::one();
    let mut has_const = false;
    for factor in flat {
        if let Some(val) = const_nonneg_rat(factor) {
            const_prod = const_prod.checked_mul(&val).ok()?;
            has_const = true;
        } else if let Expr::Pow(base, exp) = factor
            && let Some(k) = as_i64(exp).filter(|k| *k >= 1)
            && !contains_imaginary(base)
        {
            let entry = powers.entry(base.as_ref().clone()).or_insert(0);
            *entry = entry.checked_add(k)?;
        } else if !contains_imaginary(factor) {
            let entry = powers.entry(factor.clone()).or_insert(0);
            *entry = entry.checked_add(1)?;
        } else {
            inside.push(factor.clone());
        }
    }
    for (base, exp) in powers {
        let even = exp / 2;
        if even >= 1 && exp % 2 == 0 {
            let pow = Expr::pow(base, Expr::int(2 * even));
            outside.push(square_root_of_power(&pow)?);
        } else {
            inside.push(if exp == 1 {
                base
            } else {
                Expr::pow(base, Expr::int(exp))
            });
        }
    }
    Some((const_prod, has_const))
}

fn sqrt_of_product(factors: &[Expr]) -> Option<Expr> {
    let mut outside = Vec::new();
    let mut inside = Vec::new();
    let (const_prod, has_const) = collect_product_powers(factors, &mut outside, &mut inside)?;
    if has_const {
        if let Ok(surd) = QuadSurd::from_sqrt_rat(&const_prod) {
            if surd.b().is_zero() {
                if !surd.a().is_one() {
                    outside.push(rat_to_expr(surd.a()));
                }
            } else {
                if !surd.b().is_one() {
                    outside.push(rat_to_expr(surd.b()));
                }
                inside.push(Expr::Int(surd.d().clone()));
            }
        } else {
            inside.push(rat_to_expr(&const_prod));
        }
    }
    if outside.is_empty() || residual_is_negative(&inside) {
        return None;
    }
    if !inside.is_empty() {
        let out_syms: std::collections::BTreeSet<_> =
            outside.iter().flat_map(Expr::free_symbols).collect();
        let shares_var = inside
            .iter()
            .any(|item| item.free_symbols().iter().any(|sym| out_syms.contains(sym)));
        if shares_var && !inside.iter().all(positive_constant) {
            return None;
        }
        outside.push(Expr::func(FuncKind::Sqrt, vec![product(inside)]));
    }
    outside.sort();
    Some(Expr::mul(outside))
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn product(mut factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}

fn residual_is_negative(factors: &[Expr]) -> bool {
    if factors.is_empty() {
        return false;
    }
    let mut sign = 1i8;
    for factor in factors {
        if let Some(value) = literal_rat(factor) {
            if value.is_zero() {
                return false;
            }
            if value.is_negative() {
                sign = -sign;
            }
        } else if let Some(value) = super::exact_eval::constant_expr_value(factor) {
            match value.sign_real().ok() {
                Some(core::cmp::Ordering::Equal) => return false,
                Some(core::cmp::Ordering::Less) => sign = -sign,
                Some(core::cmp::Ordering::Greater) => {}
                None => return true,
            }
        } else if !positive_constant(factor) {
            return factor.free_symbols().is_empty();
        }
    }
    sign < 0
}

/// `sqrt(c) * sqrt(c) = c` for a provably non-negative constant `c`.
pub(crate) fn sqrt_square_product(items: &[Expr]) -> Option<Expr> {
    let [left, right] = items else {
        return None;
    };
    let (Expr::Func(FuncKind::Sqrt, left_args), Expr::Func(FuncKind::Sqrt, right_args)) =
        (left, right)
    else {
        return None;
    };
    let ([left_arg], [right_arg]) = (left_args.as_slice(), right_args.as_slice()) else {
        return None;
    };
    if left_arg != right_arg {
        return None;
    }
    let non_negative =
        positive_constant(left_arg) || literal_rat(left_arg).is_some_and(|value| value.is_zero());
    non_negative.then(|| left_arg.clone())
}

fn positive_constant(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_positive(),
        Expr::Rat(value) => value.is_positive(),
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        _ => false,
    }
}

pub(super) fn expand_real_squares(expr: &Expr) -> Option<Expr> {
    fn visit(expr: &mut Expr) -> bool {
        match expr {
            Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
                if !crate::poly::unipoly::total_polynomial(&args[0]) {
                    return false;
                }
                let Some(base) = perfect_square_base(&args[0]) else {
                    return false;
                };
                *expr = Expr::func(FuncKind::Abs, vec![base]);
                true
            }
            Expr::Add(v) | Expr::Mul(v) => {
                let mut changed = false;
                for item in v {
                    changed |= visit(item);
                }
                changed
            }
            Expr::Pow(base, _) => visit(base),
            _ => false,
        }
    }
    let mut expanded = expr.clone();
    visit(&mut expanded).then_some(expanded)
}

pub(super) fn perfect_square_base(radicand: &Expr) -> Option<Expr> {
    if !matches!(radicand, Expr::Add(_)) || contains_imaginary(radicand) {
        return None;
    }
    let symbols = radicand.free_symbols();
    if symbols.len() != 1 {
        return None;
    }
    let var = symbols.iter().next()?;
    let poly = UniPoly::from_expr(radicand, var).ok().flatten()?;
    Some(poly_square_root(&poly)?.to_expr(var))
}

/// Returns the rational polynomial `q` with `q*q == p`, when it exists.
fn poly_square_root(p: &UniPoly) -> Option<UniPoly> {
    let degree = p.degree()?;
    if !degree.is_multiple_of(2) {
        return None;
    }
    let half = degree / 2;
    let lead = QuadSurd::from_sqrt_rat(&p.coeff(degree)).ok()?;
    if !lead.b().is_zero() {
        return None;
    }
    let two_lead = lead
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    if two_lead.is_zero() {
        return None;
    }
    let mut root = vec![QuadSurd::from_rat(&Rat::zero()); half + 1];
    root[half] = lead;
    for k in (0..half).rev() {
        let mut sum = QuadSurd::from_rat(&Rat::zero());
        for i in (k + 1)..half {
            let term = root[i].checked_mul(&root[half + k - i]).ok()?;
            sum = sum.checked_add(&term).ok()?;
        }
        let numerator = QuadSurd::from_rat(&p.coeff(half + k))
            .checked_sub(&sum)
            .ok()?;
        let value = numerator.checked_div(&two_lead).ok()?;
        if !value.b().is_zero() {
            return None;
        }
        root[k] = value;
    }
    let coeffs = root
        .iter()
        .map(|value| value.a().clone())
        .collect::<Vec<_>>();
    let candidate = UniPoly::from_coeffs(coeffs).ok()?;
    (candidate.checked_mul(&candidate).ok()? == *p).then_some(candidate)
}

/// Reduces `(u^n)^(1/n)` to `u` (odd `n`) or `|u|` (even `n`), and `u^0 -> 1`
/// when `u` is a provably nonzero real constant.
pub(crate) fn power_root_or_zero_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if let Some(exp_rat) = literal_rat(exponent) {
        if exp_rat.is_zero() && super::domain_filter_log_ext::is_interval_nonzero(base) {
            return Some(Expr::int(1));
        }
        if exp_rat.numer().is_one()
            && let Some(deg) = exp_rat.denom().to_i64().filter(|&d| d >= 2)
            && let Expr::Pow(inner, inner_exp) = base
            && as_i64(inner_exp) == Some(deg)
            && !contains_imaginary(inner)
        {
            return Some(if deg % 2 == 0 {
                Expr::func(FuncKind::Abs, vec![inner.as_ref().clone()])
            } else {
                inner.as_ref().clone()
            });
        }
    }
    None
}

fn literal_rat(expr: &Expr) -> Option<crate::num::Rat> {
    match expr {
        Expr::Int(v) => Some(crate::num::Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Pow(base, exp) if as_i64(exp) == Some(-1) => match base.as_ref() {
            Expr::Int(d) if !d.is_zero() => {
                crate::num::Rat::new(crate::num::Int::one(), d.clone()).ok()
            }
            _ => None,
        },
        Expr::Mul(items) if items.len() == 2 => {
            let a = literal_rat(&items[0])?;
            let b = literal_rat(&items[1])?;
            a.checked_mul(&b).ok()
        }
        _ => None,
    }
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(crate::ast::MathConst::I)) || expr.any_child(contains_imaginary)
}

fn as_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        _ => None,
    }
}

fn radicand_value(expr: &Expr) -> Option<i64> {
    if let Some(value) = as_i64(expr) {
        return Some(value);
    }
    let value = QuadSurd::try_from_expr(expr).ok().flatten()?;
    if !value.b().is_zero() || !value.a().is_integer() {
        return None;
    }
    value.a().numer().to_i64()
}

/// Exact rational `degree`-th root of a rational number, when both numerator
/// and denominator are exact `degree`-th powers.
pub(crate) fn exact_rat_root(value: &Rat, degree: u32) -> Option<Rat> {
    let n = exact_i64_root(value.numer().to_i64()?, degree)?;
    let d = exact_i64_root(value.denom().to_i64()?, degree)?;
    Rat::new(crate::num::Int::from_i64(n), crate::num::Int::from_i64(d)).ok()
}

fn exact_i64_root(value: i64, degree: u32) -> Option<i64> {
    if degree == 0 || (value < 0 && degree.is_multiple_of(2)) {
        return None;
    }
    let magnitude = integer_nth_root(value.unsigned_abs(), degree)?;
    let root = i64::try_from(magnitude).ok()?;
    Some(if value < 0 { -root } else { root })
}

fn integer_nth_root(value: u64, degree: u32) -> Option<u64> {
    if degree == 0 {
        return None;
    }
    if degree == 1 || value <= 1 {
        return Some(value);
    }
    let (mut low, mut high) = (1u64, value);
    while low <= high {
        let mid = low + (high - low) / 2;
        match mid.checked_pow(degree) {
            Some(power) if power == value => return Some(mid),
            Some(power) if power < value => low = mid + 1,
            _ => high = mid.checked_sub(1)?,
        }
    }
    None
}
