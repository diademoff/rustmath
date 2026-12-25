//! Sound real-domain algebraic/radical/exponential normalizer for `verify`.
//!
//! Used by `check_derivative`, `check_antiderivative`, and `trig_equiv` to prove
//! exact symbolic equivalences involving:
//! - `sqrt(u^(2k)) = |u|^k` (unconditional on `R`)
//! - `|u|^(2k) = u^(2k)` (unconditional on `R` where defined)
//! - odd roots `root(d, u^(k*d)) = u^k`, `root(d, u^k) = root(d, u)^k`, and
//!   polynomial reduction modulo `root(d, u)^d = u` (unconditional on `R`)
//! - positive constant-base exponentials `a^u = e^(u * ln(a))` (`a > 0`)
//! - domain-guarded `ln` splits and `b^(e + k) = b^e * b^k` when `domain` proves `b > 0`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, MathConst};
use crate::num::{Int, Rat};

use super::calc_deriv_equiv_rad::{
    guarded_power, odd_root_poly_equiv, phase_shift_half_pi, sqrt_pull_sq_denom,
};
use super::domain_check_imply::covers_set;
use super::{eval, exact_eval, trig_equiv};

const MAX_DEPTH: usize = 32;

/// Normalizes exact real-domain identities (e.g. `e^(ln(c)) = c` for `c > 0`, exact `atan`).
pub(super) fn normalize_real(expr: &Expr) -> Expr {
    normalize_expr(expr, Some(&Domain::real()), 0)
}

/// Proves `a == b` over `R` using exact total and domain-guarded identities.
pub(crate) fn equivalent_in_domain(a: &Expr, b: &Expr, domain: &Domain) -> bool {
    if !matches!(domain.base_set, BaseSet::Real | BaseSet::Integer)
        || a.node_count() > 512
        || b.node_count() > 512
        || contains_complex(a, 0)
        || contains_complex(b, 0)
    {
        return false;
    }
    let na = normalize_expr(a, Some(domain), 0);
    let nb = normalize_expr(b, Some(domain), 0);
    if trig_equiv::equivalent(&na, &nb) {
        return true;
    }
    super::calc_deriv_terms::equivalent(&na, &nb)
        || odd_root_poly_equiv(&na, &nb).unwrap_or(false)
        || super::odd_substitution::equivalent(a, b, domain) == Some(true)
}

fn contains_complex(expr: &Expr, depth: usize) -> bool {
    depth > MAX_DEPTH
        || matches!(expr, Expr::Const(MathConst::I | MathConst::Infinity))
        || expr.any_child(|c| contains_complex(c, depth + 1))
}

fn normalize_expr(expr: &Expr, domain: Option<&Domain>, depth: usize) -> Expr {
    if depth > MAX_DEPTH {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => normalize_add(items, domain, next),
        Expr::Mul(items) => normalize_mul(items, domain, next),
        Expr::Pow(base, exp) => {
            let b = normalize_expr(base, domain, next);
            let e = normalize_expr(exp, domain, next);
            normalize_pow(b, e, domain, next)
        }
        Expr::Func(kind, args) => {
            let norm: Vec<Expr> = args
                .iter()
                .map(|a| normalize_expr(a, domain, next))
                .collect();
            normalize_func(*kind, norm, domain, next)
        }
        other => other.clone(),
    }
}

fn normalize_add(items: &[Expr], domain: Option<&Domain>, depth: usize) -> Expr {
    let mut flat = Vec::new();
    let mut const_sum = Rat::zero();
    for item in items {
        match normalize_expr(item, domain, depth) {
            Expr::Add(sub) => {
                for s in sub {
                    push_add_term(s, &mut flat, &mut const_sum);
                }
            }
            other => push_add_term(other, &mut flat, &mut const_sum),
        }
    }
    if !const_sum.is_zero() {
        flat.push(rat_to_expr(&const_sum));
    }
    flat.sort();
    match flat.len() {
        0 => Expr::int(0),
        1 => flat.remove(0),
        _ => Expr::add(flat),
    }
}

fn normalize_mul(items: &[Expr], domain: Option<&Domain>, depth: usize) -> Expr {
    let mut flat = Vec::new();
    for item in items {
        match normalize_expr(item, domain, depth) {
            Expr::Mul(sub) => flat.extend(sub),
            Expr::Int(v) if v.is_one() => {}
            other => flat.push(other),
        }
    }
    super::calc_deriv_terms::fold_integers(&mut flat);
    match flat.len() {
        0 => Expr::int(1),
        1 => flat.remove(0),
        _ => Expr::mul(flat),
    }
}

fn push_add_term(term: Expr, flat: &mut Vec<Expr>, const_sum: &mut Rat) {
    if let Some(r) = exact_eval::constant_rational(&term)
        && let Ok(next) = const_sum.checked_add(&r)
    {
        *const_sum = next;
    } else {
        flat.push(term);
    }
}

fn normalize_func(kind: FuncKind, args: Vec<Expr>, domain: Option<&Domain>, depth: usize) -> Expr {
    match (kind, args.as_slice()) {
        (FuncKind::Sqrt, [u]) => {
            if let Some(factors) = super::calc_deriv_terms::root_of_exp_factors(&Expr::int(2), u) {
                return Expr::pow(
                    Expr::constant(MathConst::E),
                    normalize_mul(&factors, domain, depth + 1),
                );
            }
            guarded_power(u, 2, domain, true)
                .or_else(|| super::calc_deriv_terms::eval_const_sqrt(u))
                .or_else(|| sqrt_even_power(u))
                .or_else(|| super::exact_eval_root::sqrt_reduction(std::slice::from_ref(u)))
                .or_else(|| sqrt_pull_sq_denom(u, false, domain))
                .unwrap_or_else(|| Expr::func(FuncKind::Sqrt, args))
        }
        (FuncKind::Root, [deg, u]) => normalize_root(deg, u, domain, depth),
        (FuncKind::Sin | FuncKind::Cos, [u]) => {
            if let Some(shifted) = phase_shift_half_pi(kind, u) {
                return shifted;
            }
            Expr::func(kind, args)
        }
        (FuncKind::Atan, [u]) => {
            super::calc_deriv_terms::eval_exact_atan(u).unwrap_or_else(|| Expr::func(kind, args))
        }
        (FuncKind::Ln, [u]) => super::calc_deriv_terms::ln_small_int_power(u)
            .or_else(|| domain.and_then(|dom| expand_guarded_ln(u, dom)))
            .unwrap_or_else(|| Expr::func(FuncKind::Ln, args)),
        (FuncKind::Log, [u, b]) => super::calc_deriv_equiv_rad::normalize_log_base(u, b, domain)
            .unwrap_or_else(|| Expr::func(kind, args)),
        (FuncKind::Log10, [u]) => {
            super::calc_deriv_equiv_rad::normalize_log_base(u, &Expr::int(10), domain)
                .unwrap_or_else(|| Expr::func(kind, args))
        }
        (FuncKind::Abs, [u]) if domain.is_some_and(|d| positive_under(d, u)) => u.clone(),
        _ => Expr::func(kind, args),
    }
}

fn normalize_root(deg: &Expr, u: &Expr, domain: Option<&Domain>, depth: usize) -> Expr {
    if let Some(factors) = super::calc_deriv_terms::root_of_exp_factors(deg, u) {
        return Expr::pow(
            Expr::constant(MathConst::E),
            normalize_mul(&factors, domain, depth + 1),
        );
    }
    if let Some(d) = exact_int(deg).filter(|d| *d >= 2 && d % 2 == 0)
        && let Some(power) = guarded_power(u, d, domain, false)
    {
        return power;
    }
    if let Some(d) = exact_odd_degree(deg)
        && let Some(reduced) =
            odd_root_of_power(d, u).or_else(|| super::odd_substitution::monic_square(u, d))
    {
        return reduced;
    }
    if let Some(dom) = domain
        && positive_under(dom, u)
        && nonzero_under(dom, deg)
    {
        return normalize_pow(
            u.clone(),
            Expr::pow(deg.clone(), Expr::int(-1)),
            domain,
            depth + 1,
        );
    }
    Expr::func(FuncKind::Root, vec![deg.clone(), u.clone()])
}

fn normalize_pow(base: Expr, exp: Expr, domain: Option<&Domain>, depth: usize) -> Expr {
    if depth > MAX_DEPTH {
        return Expr::pow(base, exp);
    }
    if let Expr::Func(FuncKind::Abs, args) = &base
        && let [inner] = args.as_slice()
        && let Some(n) = exact_int(&exp).filter(|&k| k != 0 && k % 2 == 0)
    {
        return Expr::pow(inner.clone(), Expr::int(n));
    }
    if let Expr::Mul(factors) = &base
        && let Some(k @ (-2 | -1 | 2)) = exact_int(&exp)
    {
        let distributed = factors
            .iter()
            .map(|f| normalize_pow(f.clone(), Expr::int(k), domain, depth + 1))
            .collect();
        return Expr::mul(distributed);
    }
    if let Some(r) = exact_eval::constant_rational(&exp)
        && r.denom() == Int::from_i64(2)
        && let Some(num @ (-1 | 1)) = r.numer().to_i64()
        && let Some(reduced) = sqrt_pull_sq_denom(&base, num < 0, domain)
    {
        return reduced;
    }
    normalize_pow_exp_root(base, exp, domain, depth)
}

fn normalize_pow_exp_root(base: Expr, exp: Expr, domain: Option<&Domain>, depth: usize) -> Expr {
    if let Some(val) = super::calc_deriv_terms::eval_exp_ln(&base, &exp) {
        return val;
    }
    if let Expr::Pow(inner, inner_exp) = &base
        && matches!(inner.as_ref(), Expr::Const(MathConst::E))
        && let Some(outer_k) = exact_int(&exp).filter(|&k| k != 0)
    {
        let mut factors = vec![Expr::int(outer_k)];
        match inner_exp.as_ref() {
            Expr::Mul(sub) => factors.extend(sub.iter().cloned()),
            other => factors.push(other.clone()),
        }
        super::calc_deriv_terms::fold_integers(&mut factors);
        return Expr::pow(Expr::constant(MathConst::E), Expr::mul(factors));
    }
    if let Expr::Pow(inner, inner_exp) = &base
        && let Some(outer_k) = exact_int(&exp).filter(|&k| k != 0)
        && let Some(inner_r) = exact_eval::constant_rational(inner_exp)
        && !inner_r.is_zero()
        && is_odd_int(&inner_r.denom())
        && (!(inner_r.is_negative() && outer_k < 0)
            || domain.is_some_and(|dom| nonzero_under(dom, inner)))
        && let Ok(prod) = inner_r.checked_mul(&Rat::from_i64(outer_k))
    {
        return normalize_pow((**inner).clone(), rat_to_expr(&prod), domain, depth + 1);
    }
    if let Some(r) = exact_eval::constant_rational(&exp)
        && let Some(d) = r.denom().to_i64().filter(|&d| d >= 3 && d % 2 == 1)
        && let Some(num) = r.numer().to_i64()
        && let Some(reduced) = odd_root_of_power(d, &base)
    {
        return Expr::pow(reduced, Expr::int(num));
    }
    if let Some(split) = super::calc_deriv_terms::split_pos_const_product_pow(&base, &exp) {
        return normalize_mul(&split, domain, depth + 1);
    }
    if let Some(r) = exact_eval::constant_rational(&base).filter(|r| r.is_positive() && !r.is_one())
        && !exp.free_symbols().is_empty()
    {
        return exp_of_const_base(&r, exp);
    }
    if let Some(dom) = domain
        && let Some(rewritten) = normalize_guarded_pow(&base, &exp, dom)
    {
        return rewritten;
    }
    Expr::pow(base, exp)
}

fn normalize_guarded_pow(base: &Expr, exp: &Expr, domain: &Domain) -> Option<Expr> {
    // `(u^e1)^k -> u^(k * e1)` for nonzero integer `k` when `u > 0`.
    if let Expr::Pow(inner, inner_exp) = base
        && let Some(k) = exact_int(exp).filter(|&k| k != 0)
        && positive_under(domain, inner)
    {
        return Some(Expr::pow(
            (**inner).clone(),
            Expr::mul(vec![Expr::int(k), (**inner_exp).clone()]),
        ));
    }
    // `(1/u)^e -> u^(-e)` when `u > 0` (or `1/u > 0`).
    if let Expr::Pow(inner, inner_exp) = base
        && exact_int(inner_exp) == Some(-1)
        && (positive_under(domain, inner) || positive_under(domain, base))
    {
        return Some(Expr::pow(
            (**inner).clone(),
            Expr::mul(vec![Expr::int(-1), exp.clone()]),
        ));
    }
    // `b^(e + k) -> b^e * b^k` for integer `k` when `b > 0`.
    if let Expr::Add(terms) = exp
        && positive_under(domain, base)
    {
        let (mut int_shift, mut rest) = (0i64, Vec::new());
        for t in terms {
            if let Some(k) = exact_int(t) {
                int_shift = int_shift.checked_add(k)?;
            } else {
                rest.push(t.clone());
            }
        }
        if int_shift != 0 && !rest.is_empty() {
            let sym_exp = if rest.len() == 1 {
                rest.remove(0)
            } else {
                Expr::add(rest)
            };
            return Some(Expr::mul(vec![
                Expr::pow(base.clone(), sym_exp),
                Expr::pow(base.clone(), Expr::int(int_shift)),
            ]));
        }
    }
    None
}

fn exp_of_const_base(base: &Rat, exp: Expr) -> Expr {
    // Pull out exact integer power `b^k` (e.g. `4 = 2^2`, `9 = 3^2`) so `(2^x)^2 == 4^x`.
    let (root_base, mult) = extract_perfect_power(base);
    let ln_base = Expr::ln(rat_to_expr(&root_base));
    let exponent = if mult == 1 {
        Expr::mul(vec![exp, ln_base])
    } else {
        Expr::mul(vec![Expr::int(mult), exp, ln_base])
    };
    Expr::pow(Expr::constant(MathConst::E), exponent)
}

fn extract_perfect_power(r: &Rat) -> (Rat, i64) {
    if !r.is_integer() {
        return (r.clone(), 1);
    }
    let Some(n) = r.numer().to_i64().filter(|v| (4..=1024).contains(v)) else {
        return (r.clone(), 1);
    };
    for k in (2..=10u32).rev() {
        let mut b = 2i64;
        while let Some(p) = b.checked_pow(k) {
            if p == n {
                return (Rat::from_i64(b), i64::from(k));
            }
            if p > n {
                break;
            }
            b += 1;
        }
    }
    (r.clone(), 1)
}

fn sqrt_even_power(u: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = u else {
        return None;
    };
    let n = exact_int(exp).filter(|&k| k >= 2 && k % 2 == 0)?;
    let half = n / 2;
    let inner = if half == 1 {
        (**base).clone()
    } else {
        Expr::pow((**base).clone(), Expr::int(half))
    };
    Some(if half % 2 == 0 {
        inner
    } else {
        Expr::func(FuncKind::Abs, vec![inner])
    })
}

pub(super) fn nonzero_under(domain: &Domain, expr: &Expr) -> bool {
    if exact_eval::constant_expr_value(expr).is_some_and(|v| !v.is_zero()) {
        return true;
    }
    let mut req = BTreeSet::new();
    req.insert(Constraint::NonZero(expr.clone()));
    covers_set(domain, &req).is_ok()
}

fn odd_root_of_power(d: i64, u: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = u else {
        return None;
    };
    let k = exact_int(exp)?;
    if k == 0 {
        return Some(Expr::int(1));
    }
    if k % d == 0 {
        let q = k / d;
        return Some(if q == 1 {
            (**base).clone()
        } else {
            Expr::pow((**base).clone(), Expr::int(q))
        });
    }
    let root = Expr::func(FuncKind::Root, vec![Expr::int(d), (**base).clone()]);
    Some(Expr::pow(root, Expr::int(k)))
}

fn expand_guarded_ln(u: &Expr, domain: &Domain) -> Option<Expr> {
    match u {
        Expr::Pow(base, exp) => {
            let k = exact_int(exp).filter(|&k| k != 0)?;
            if k % 2 == 0 {
                return Some(Expr::mul(vec![
                    Expr::int(k),
                    Expr::ln(Expr::func(FuncKind::Abs, vec![(**base).clone()])),
                ]));
            }
            if positive_under(domain, base) || positive_under(domain, u) {
                return Some(Expr::mul(vec![Expr::int(k), Expr::ln((**base).clone())]));
            }
            None
        }
        Expr::Mul(factors) if factors.len() >= 2 => {
            let mut terms = Vec::with_capacity(factors.len());
            for f in factors {
                let part = ln_guarded_factor(f, domain)?;
                terms.push(part);
            }
            Some(Expr::add(terms))
        }
        _ => None,
    }
}

fn ln_guarded_factor(factor: &Expr, domain: &Domain) -> Option<Expr> {
    if let Expr::Pow(base, exp) = factor
        && let Some(k) = exact_int(exp).filter(|&k| k != 0)
    {
        if k % 2 == 0 {
            return Some(Expr::mul(vec![
                Expr::int(k),
                Expr::ln(Expr::func(FuncKind::Abs, vec![(**base).clone()])),
            ]));
        }
        if positive_under(domain, base) {
            return Some(Expr::mul(vec![Expr::int(k), Expr::ln((**base).clone())]));
        }
        return None;
    }
    positive_under(domain, factor).then(|| Expr::ln(factor.clone()))
}

pub(super) fn positive_under(domain: &Domain, expr: &Expr) -> bool {
    if exact_eval::is_provably_positive_const(expr) {
        return true;
    }
    let mut req = BTreeSet::new();
    req.insert(Constraint::Positive(expr.clone()));
    if covers_set(domain, &req).is_ok() {
        return true;
    }
    // `1/u > 0` implies `u > 0` on `R`.
    let mut recip = BTreeSet::new();
    recip.insert(Constraint::Positive(Expr::pow(expr.clone(), Expr::int(-1))));
    covers_set(domain, &recip).is_ok()
}

pub(super) fn exact_int(expr: &Expr) -> Option<i64> {
    eval::constant_value(expr)
        .filter(|v| v.b().is_zero() && v.a().is_integer())
        .and_then(|v| v.a().numer().to_i64())
}

pub(super) fn exact_odd_degree(expr: &Expr) -> Option<i64> {
    exact_int(expr).filter(|&d| d >= 3 && d % 2 == 1)
}

fn is_odd_int(value: &Int) -> bool {
    value
        .checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|rem| !rem.is_zero())
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
