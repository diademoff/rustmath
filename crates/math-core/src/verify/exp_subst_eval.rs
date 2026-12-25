//! Exact prime-factorized constant exponential evaluation and sign checks for TCB verification.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval;
use super::exp_common_verify::factor_int;

/// Proves a substituted constant exponential sum `left - right == 0` by grouping
/// every term by its fractional prime-exponent signature, or proving equal
/// prime-exponent `QuadSurd` products `prod p^{e_p(left)} == prod p^{e_p(right)}`.
pub(crate) fn substituted_exp_sum_zero(left: &Expr, right: &Expr) -> bool {
    if substituted_exp_surd_equal(left, right) {
        return true;
    }
    let mut raw = Vec::new();
    if flatten_scaled(left, &Rat::one(), &mut raw).is_none()
        || flatten_scaled(right, &Rat::from_i64(-1), &mut raw).is_none()
        || raw.is_empty()
    {
        return false;
    }
    let mut groups: BTreeMap<BTreeMap<i64, Rat>, Rat> = BTreeMap::new();
    for (scale, term) in raw {
        let Some((coeff, frac_sig)) = eval_const_exp_term(&term, &scale) else {
            return false;
        };
        let entry = groups.entry(frac_sig).or_insert_with(Rat::zero);
        let Ok(next) = entry.checked_add(&coeff) else {
            return false;
        };
        *entry = next;
    }
    groups.values().all(Rat::is_zero)
}

/// Returns true when a substituted constant expression is a product of positive
/// rational constants and real-valued powers/roots of positive rational bases.
pub(crate) fn const_exp_product_positive(expr: &Expr) -> bool {
    if eval_const_exp_term(expr, &Rat::one()).is_some_and(|(coeff, _)| coeff.is_positive()) {
        return true;
    }
    let mut map = BTreeMap::new();
    surd_prime_exponents(expr, &QuadSurd::from_rat(&Rat::one()), &mut map)
}

pub(crate) fn substituted_exp_surd_equal(left: &Expr, right: &Expr) -> bool {
    let (mut ml, mut mr) = (BTreeMap::new(), BTreeMap::new());
    let one = QuadSurd::from_rat(&Rat::one());
    if !surd_prime_exponents(left, &one, &mut ml) || !surd_prime_exponents(right, &one, &mut mr) {
        return false;
    }
    ml.retain(|_, v| !v.is_zero());
    mr.retain(|_, v| !v.is_zero());
    ml == mr
}

/// Evaluates a constant expression involving exact `QuadSurd` arithmetic and
/// rational/surd-exponent logarithms (`log_B(B^t) = t`).
pub(crate) fn eval_const_exp_surd(expr: &Expr, depth: usize) -> Option<QuadSurd> {
    if depth > 48 {
        return None;
    }
    if let Some(v) = exact_eval::constant_expr_value(expr) {
        return Some(v);
    }
    if let Some(r) = eval_const_exp_rat(expr, depth) {
        return Some(QuadSurd::from_rat(&r));
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_fold(QuadSurd::from_rat(&Rat::zero()), |acc, x| {
                acc.checked_add(&eval_const_exp_surd(x, depth + 1)?).ok()
            }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(QuadSurd::from_rat(&Rat::one()), |acc, x| {
                acc.checked_mul(&eval_const_exp_surd(x, depth + 1)?).ok()
            }),
        Expr::Pow(b, e) => {
            let bv = eval_const_exp_surd(b, depth + 1)?;
            let er = eval_const_exp_rat(e, depth + 1)?;
            let ei = i32::try_from(er.is_integer().then(|| er.numer().to_i64()).flatten()?).ok()?;
            if !(-8..=8).contains(&ei) {
                return None;
            }
            if ei >= 0 {
                bv.checked_pow(ei.unsigned_abs()).ok()
            } else {
                QuadSurd::from_rat(&Rat::one())
                    .checked_div(&bv.checked_pow(ei.unsigned_abs()).ok()?)
                    .ok()
            }
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => surd_log_ratio(&args[0], &args[1]),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            surd_log_ratio(&args[0], &Expr::int(10))
        }
        _ => None,
    }
}

fn surd_log_ratio(arg: &Expr, base: &Expr) -> Option<QuadSurd> {
    let one = QuadSurd::from_rat(&Rat::one());
    let zero = || QuadSurd::from_rat(&Rat::zero());
    let (mut ma, mut mb) = (BTreeMap::new(), BTreeMap::new());
    if !surd_prime_exponents(arg, &one, &mut ma) || !surd_prime_exponents(base, &one, &mut mb) {
        return None;
    }
    ma.retain(|_, v| !v.is_zero());
    mb.retain(|_, v| !v.is_zero());
    let (&p0, b0) = mb.iter().next()?;
    let a0 = ma.get(&p0).cloned().unwrap_or_else(zero);
    let ratio = a0.checked_div(b0).ok()?;
    for p in mb.keys().chain(ma.keys()) {
        let bp = mb.get(p).cloned().unwrap_or_else(zero);
        let ap = ma.get(p).cloned().unwrap_or_else(zero);
        if bp.checked_mul(&ratio).ok()? != ap {
            return None;
        }
    }
    Some(ratio)
}

/// Maps a primitive prime base `unit` raised to `QuadSurd` exponent `t` into a
/// canonical `QuadSurd` expression (when half-integer) or `B^t` power expression.
pub(crate) fn prime_vec_pow_expr(unit: &BTreeMap<i64, Rat>, t: &QuadSurd) -> Option<Expr> {
    if t.b().is_zero()
        && let Some(scaled) = scale_vec(unit, t.a())
        && let Some(surd) = prime_vec_to_surd_local(&scaled)
    {
        return Some(surd.to_expr());
    }
    let mut base = Rat::one();
    for (&p, e) in unit {
        if !e.is_integer() {
            return None;
        }
        let ei = i32::try_from(e.numer().to_i64()?).ok()?;
        if !(-8..=8).contains(&ei) {
            return None;
        }
        base = base
            .checked_mul(&Rat::from_i64(p).checked_pow(ei).ok()?)
            .ok()?;
    }
    let b_expr = if base.is_integer() {
        Expr::Int(base.numer())
    } else {
        Expr::Rat(base)
    };
    Some(Expr::pow(b_expr, t.to_expr()))
}

fn prime_vec_to_surd_local(vec: &BTreeMap<i64, Rat>) -> Option<QuadSurd> {
    let (mut rat_part, mut rad) = (Rat::one(), 1i64);
    for (&p, e) in vec {
        let den = e.denom().to_i64()?;
        if den != 1 && den != 2 {
            return None;
        }
        let fi = i32::try_from(e.numer().checked_div_euclid(&e.denom()).ok()?.to_i64()?).ok()?;
        if !(-10..=10).contains(&fi) {
            return None;
        }
        if fi != 0 {
            rat_part = rat_part
                .checked_mul(&Rat::from_i64(p).checked_pow(fi).ok()?)
                .ok()?;
        }
        if den == 2 {
            rad = rad.checked_mul(p)?;
        }
    }
    if rad == 1 {
        Some(QuadSurd::from_rat(&rat_part))
    } else {
        QuadSurd::from_rat(&rat_part)
            .checked_mul(&QuadSurd::from_sqrt_rat(&Rat::from_i64(rad)).ok()?)
            .ok()
    }
}

fn surd_prime_exponents(expr: &Expr, scale: &QuadSurd, out: &mut BTreeMap<i64, QuadSurd>) -> bool {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        let Some(pv) = rat_prime_vec(&r) else {
            return false;
        };
        for (p, m) in pv {
            let Ok(delta) = scale.checked_mul(&QuadSurd::from_rat(&m)) else {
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
        return true;
    }
    match expr {
        Expr::Mul(xs) => xs.iter().all(|x| surd_prime_exponents(x, scale, out)),
        Expr::Pow(b, e) => {
            let Some(ev) = eval_const_exp_surd(e, 0) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&ev) else {
                return false;
            };
            surd_prime_exponents(b, &next, out)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let Ok(half) = Rat::new(Int::one(), Int::from_i64(2)) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&QuadSurd::from_rat(&half)) else {
                return false;
            };
            surd_prime_exponents(&args[0], &next, out)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Some(ni) = eval_const_exp_rat(&args[0], 0)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&k| (2..=12).contains(&k))
            else {
                return false;
            };
            let Ok(inv) = Rat::new(Int::one(), Int::from_i64(ni)) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&QuadSurd::from_rat(&inv)) else {
                return false;
            };
            surd_prime_exponents(&args[1], &next, out)
        }
        _ => false,
    }
}

pub(super) fn rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn flatten_mul_expr(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul_expr(x, out)),
        _ => out.push(expr.clone()),
    }
}

pub(super) fn rat_prime_vec(r: &Rat) -> Option<BTreeMap<i64, Rat>> {
    if !r.is_positive() {
        return None;
    }
    let (n, d) = (r.numer().to_i64()?, r.denom().to_i64()?);
    if n <= 0 || d <= 0 || n > 10_000_000 || d > 10_000_000 {
        return None;
    }
    let mut out = BTreeMap::new();
    for (p, m) in factor_int(n) {
        out.insert(p, Rat::from_i64(m));
    }
    for (p, m) in factor_int(d) {
        let cur = out.get(&p).cloned().unwrap_or_else(Rat::zero);
        let next = cur.checked_sub(&Rat::from_i64(m)).ok()?;
        if next.is_zero() {
            out.remove(&p);
        } else {
            out.insert(p, next);
        }
    }
    Some(out)
}

pub(super) fn scale_vec(vec: &BTreeMap<i64, Rat>, factor: &Rat) -> Option<BTreeMap<i64, Rat>> {
    let mut out = BTreeMap::new();
    for (p, v) in vec {
        let next = v.checked_mul(factor).ok()?;
        if !next.is_zero() {
            out.insert(*p, next);
        }
    }
    Some(out)
}

pub(super) fn add_scaled_vec(
    target: &mut BTreeMap<i64, Rat>,
    src: &BTreeMap<i64, Rat>,
    scale: &Rat,
) -> Option<()> {
    for (p, m) in src {
        let delta = m.checked_mul(scale).ok()?;
        let next = target
            .get(p)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(&delta)
            .ok()?;
        if next.is_zero() {
            target.remove(p);
        } else {
            target.insert(*p, next);
        }
    }
    Some(())
}

pub(super) fn vec_ratio(v: &BTreeMap<i64, Rat>, unit: &BTreeMap<i64, Rat>) -> Option<Rat> {
    // The empty prime vector is 1. Its logarithm cannot be a denominator,
    // even when the argument is also 1.
    let (p0, u0) = unit.iter().next()?;
    if v.is_empty() {
        return Some(Rat::zero());
    }
    let ratio = v.get(p0)?.checked_div(u0).ok()?;
    for (p, u) in unit {
        if v.get(p)? != &u.checked_mul(&ratio).ok()? {
            return None;
        }
    }
    (v.len() == unit.len()).then_some(ratio)
}

pub(super) fn vec_to_const_rat(vec: &BTreeMap<i64, Rat>) -> Option<Rat> {
    let mut acc = Rat::one();
    for (p, e) in vec {
        let ei = i32::try_from(e.is_integer().then(|| e.numer().to_i64()).flatten()?).ok()?;
        if !(-16..=16).contains(&ei) {
            return None;
        }
        acc = acc
            .checked_mul(&Rat::from_i64(*p).checked_pow(ei).ok()?)
            .ok()?;
    }
    Some(acc)
}

pub(super) fn eval_const_exp_rat(expr: &Expr, depth: usize) -> Option<Rat> {
    if depth > 24 {
        return None;
    }
    if let Some(r) = exact_eval::constant_rational(expr) {
        return Some(r);
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |a, x| {
            a.checked_add(&eval_const_exp_rat(x, depth + 1)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(Rat::one(), |a, x| {
            a.checked_mul(&eval_const_exp_rat(x, depth + 1)?).ok()
        }),
        Expr::Pow(b, e) => {
            let b_val = eval_const_exp_rat(b, depth + 1)?;
            let e_val = eval_const_exp_rat(e, depth + 1)?;
            rat_power_exact(&b_val, &e_val)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let v = eval_const_exp_rat(&args[0], depth + 1)?;
            if v.is_zero() {
                return Some(Rat::zero());
            }
            rat_power_exact(&v, &Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_exp_rat(&args[0], depth + 1)?;
            let ni = n.is_integer().then(|| n.numer().to_i64()).flatten()?;
            let v = eval_const_exp_rat(&args[1], depth + 1)?;
            rat_power_exact(&v, &Rat::new(Int::one(), Int::from_i64(ni)).ok()?)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            vec_ratio(&const_base_primes(&args[0])?, &const_base_primes(&args[1])?)
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => vec_ratio(
            &const_base_primes(&args[0])?,
            &rat_prime_vec(&Rat::from_i64(10))?,
        ),
        _ => None,
    }
}

fn rat_power_exact(base: &Rat, exp: &Rat) -> Option<Rat> {
    if exp.is_integer() {
        let ei = i32::try_from(exp.numer().to_i64()?).ok()?;
        return (-12..=12)
            .contains(&ei)
            .then(|| base.checked_pow(ei).ok())
            .flatten();
    }
    if base.is_zero() {
        return exp.is_positive().then(Rat::zero);
    }
    vec_to_const_rat(&scale_vec(&rat_prime_vec(base)?, exp)?)
}

pub(super) fn const_base_primes(expr: &Expr) -> Option<BTreeMap<i64, Rat>> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return rat_prime_vec(&r);
    }
    match expr {
        Expr::Mul(xs) => {
            let mut acc = BTreeMap::new();
            for x in xs {
                add_scaled_vec(&mut acc, &const_base_primes(x)?, &Rat::one())?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => scale_vec(&const_base_primes(b)?, &eval_const_exp_rat(e, 0)?),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            scale_vec(&const_base_primes(&args[0])?, &half)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_exp_rat(&args[0], 0)?;
            let ni = n
                .is_integer()
                .then(|| n.numer().to_i64())
                .flatten()
                .filter(|&k| (2..=12).contains(&k))?;
            let inv = Rat::new(Int::one(), Int::from_i64(ni)).ok()?;
            scale_vec(&const_base_primes(&args[1])?, &inv)
        }
        _ => None,
    }
}

fn eval_const_exp_term(term: &Expr, scale: &Rat) -> Option<(Rat, BTreeMap<i64, Rat>)> {
    let mut coeff = scale.clone();
    let mut primes: BTreeMap<i64, Rat> = BTreeMap::new();
    let mut factors = Vec::new();
    flatten_mul_expr(term, &mut factors);
    for f in factors {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            coeff = coeff.checked_mul(&r).ok()?;
            continue;
        }
        let p_vec = const_base_primes(&f)?;
        add_scaled_vec(&mut primes, &p_vec, &Rat::one())?;
    }
    let mut frac_sig = BTreeMap::new();
    for (p, e) in primes {
        let floor_i = e.numer().checked_div_euclid(&e.denom()).ok()?.to_i64()?;
        let fi = i32::try_from(floor_i).ok()?;
        if !(-16..=16).contains(&fi) {
            return None;
        }
        if fi != 0 {
            coeff = coeff
                .checked_mul(&Rat::from_i64(p).checked_pow(fi).ok()?)
                .ok()?;
        }
        let rem = e.checked_sub(&Rat::from_i64(floor_i)).ok()?;
        if !rem.is_zero() {
            frac_sig.insert(p, rem);
        }
    }
    Some((coeff, frac_sig))
}

pub(super) fn flatten_scaled(expr: &Expr, scale: &Rat, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs.iter().try_for_each(|i| flatten_scaled(i, scale, out)),
        Expr::Mul(factors) => {
            let (mut r, mut add, mut others) = (scale.clone(), None, 0usize);
            for f in factors {
                if let Some(c) = eval_const_exp_rat(f, 0) {
                    r = r.checked_mul(&c).ok()?;
                } else if matches!(f, Expr::Add(_)) && add.is_none() {
                    add = Some(f);
                } else {
                    others += 1;
                }
            }
            if let Some(a) = add
                && others == 0
            {
                return flatten_scaled(a, &r, out);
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
