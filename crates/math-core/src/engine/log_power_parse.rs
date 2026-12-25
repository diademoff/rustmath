//! Rational-function parser in `t = log_B(x)` for power-log equations (`x^{P(log_B(x))} = c*x^r`)
//! and variable-base / polynomial logarithmic equations (`log_{x^m}(B^n)`, `log_B^2(x)`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    add_scaled_vec, const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio,
};

const MAX_POLY_DEG: usize = 6;
type PrimeVec = BTreeMap<i64, Rat>;
type RatPoly = (UniPoly, UniPoly);

pub(super) struct LogPowerReduction {
    pub(super) roots: Vec<Expr>,
    pub(super) reduced: Expr,
}

fn rp_const(r: Rat) -> Option<RatPoly> {
    Some((
        UniPoly::from_coeffs(vec![r]).ok()?,
        UniPoly::from_coeffs(vec![Rat::one()]).ok()?,
    ))
}

fn rp_t() -> Option<RatPoly> {
    Some((
        UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?,
        UniPoly::from_coeffs(vec![Rat::one()]).ok()?,
    ))
}

fn rp_norm(n: UniPoly, d: UniPoly) -> Option<RatPoly> {
    if d.is_zero() {
        return None;
    }
    if n.is_zero() {
        return rp_const(Rat::zero());
    }
    let g = n.checked_gcd(&d).ok()?;
    let (rn, _) = n.checked_div_rem(&g).ok()?;
    let (rd, _) = d.checked_div_rem(&g).ok()?;
    if rn.degree().unwrap_or(0) > MAX_POLY_DEG || rd.degree().unwrap_or(0) > MAX_POLY_DEG {
        return None;
    }
    Some((rn, rd))
}

fn rp_add((n1, d1): &RatPoly, (n2, d2): &RatPoly) -> Option<RatPoly> {
    let num = n1
        .checked_mul(d2)
        .ok()?
        .checked_add(&n2.checked_mul(d1).ok()?)
        .ok()?;
    rp_norm(num, d1.checked_mul(d2).ok()?)
}

fn rp_sub((n1, d1): &RatPoly, (n2, d2): &RatPoly) -> Option<RatPoly> {
    let num = n1
        .checked_mul(d2)
        .ok()?
        .checked_sub(&n2.checked_mul(d1).ok()?)
        .ok()?;
    rp_norm(num, d1.checked_mul(d2).ok()?)
}

fn rp_mul((n1, d1): &RatPoly, (n2, d2): &RatPoly) -> Option<RatPoly> {
    rp_norm(n1.checked_mul(n2).ok()?, d1.checked_mul(d2).ok()?)
}

fn rp_pow((n, d): &RatPoly, exp: i32, denoms: &mut Vec<UniPoly>) -> Option<RatPoly> {
    if !(-4..=4).contains(&exp) {
        return None;
    }
    if exp == 0 {
        return rp_const(Rat::one());
    }
    let (base_n, base_d) = if exp < 0 {
        denoms.push(n.clone());
        (d.clone(), n.clone())
    } else {
        (n.clone(), d.clone())
    };
    let mut acc = rp_const(Rat::one())?;
    for _ in 0..exp.unsigned_abs() {
        acc = rp_mul(&acc, &(base_n.clone(), base_d.clone()))?;
    }
    Some(acc)
}

fn primitive_prime_vec(vec: &PrimeVec) -> Option<PrimeVec> {
    if vec.is_empty() {
        return None;
    }
    let mut lcm_den = 1i64;
    for r in vec.values() {
        lcm_den = lcm_i64(lcm_den, r.denom().to_i64()?)?;
    }
    let mut ints = Vec::with_capacity(vec.len());
    for (p, r) in vec {
        let v = r.checked_mul(&Rat::from_i64(lcm_den)).ok()?;
        ints.push((*p, v.numer().to_i64()?));
    }
    let mut g = 0i64;
    for (_, v) in &ints {
        g = gcd_i64(g, v.abs());
    }
    if g <= 0 {
        return None;
    }
    let sign = if ints[0].1 < 0 { -1 } else { 1 };
    let mut out = BTreeMap::new();
    for (p, v) in ints {
        out.insert(p, Rat::from_i64((v / g) * sign));
    }
    Some(out)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a.abs(), b.abs());
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

fn collect_candidate_bases(expr: &Expr, out: &mut Vec<PrimeVec>) {
    let mut push_vec = |e: &Expr| {
        if let Some(pv) = const_base_primes(e).and_then(|v| primitive_prime_vec(&v))
            && !out.contains(&pv)
        {
            out.push(pv);
        }
    };
    match expr {
        Expr::Func(FuncKind::Log10, args) => {
            if let Some(pv) = rat_prime_vec(&Rat::from_i64(10))
                && !out.contains(&pv)
            {
                out.push(pv);
            }
            args.iter().for_each(|a| collect_candidate_bases(a, out));
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            push_vec(&args[1]);
            push_vec(&args[0]);
            args.iter().for_each(|a| collect_candidate_bases(a, out));
        }
        Expr::Pow(b, e) => {
            push_vec(b);
            collect_candidate_bases(b, out);
            collect_candidate_bases(e, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_candidate_bases(x, out));
        }
        Expr::Rel(_, a, b) => {
            collect_candidate_bases(a, out);
            collect_candidate_bases(b, out);
        }
        _ => {}
    }
}

/// Parses a positive monomial `c * x^p` into `(primes(c), p)`.
fn parse_pos_monomial(expr: &Expr, var: &SymbolId) -> Option<(PrimeVec, Rat)> {
    if let Some(pv) = const_base_primes(expr) {
        return Some((pv, Rat::zero()));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((BTreeMap::new(), Rat::one())),
        Expr::Mul(xs) => {
            let (mut pv, mut deg) = (BTreeMap::new(), Rat::zero());
            for x in xs {
                let (xp, xd) = parse_pos_monomial(x, var)?;
                add_scaled_vec(&mut pv, &xp, &Rat::one())?;
                deg = deg.checked_add(&xd).ok()?;
            }
            Some((pv, deg))
        }
        Expr::Pow(b, e) => {
            let er = eval_const_rat(e)?;
            let (bp, bd) = parse_pos_monomial(b, var)?;
            Some((scale_vec(&bp, &er)?, bd.checked_mul(&er).ok()?))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            let (bp, bd) = parse_pos_monomial(&args[0], var)?;
            Some((scale_vec(&bp, &half)?, bd.checked_mul(&half).ok()?))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_rat(&args[0])?
                .is_integer()
                .then(|| eval_const_rat(&args[0])?.numer().to_i64())
                .flatten()
                .filter(|&k| (2..=12).contains(&k))?;
            let inv = Rat::new(Int::one(), Int::from_i64(n)).ok()?;
            let (bp, bd) = parse_pos_monomial(&args[1], var)?;
            Some((scale_vec(&bp, &inv)?, bd.checked_mul(&inv).ok()?))
        }
        _ => None,
    }
}

fn log_monomial_to_poly(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    let (ap, ad) = parse_pos_monomial(arg, var)?;
    let (bp, bd) = parse_pos_monomial(base, var)?;
    if ad.is_zero() && bd.is_zero() {
        return rp_const(vec_ratio(&ap, &bp)?);
    }
    let aa = vec_ratio(&ap, unit)?;
    let ab = vec_ratio(&bp, unit)?;
    let num = UniPoly::from_coeffs(vec![aa, ad]).ok()?;
    let den = UniPoly::from_coeffs(vec![ab, bd]).ok()?;
    if den.is_zero() {
        return None;
    }
    if den.degree().unwrap_or(0) > 0 {
        denoms.push(den.clone());
    }
    rp_norm(num, den)
}

fn expr_to_rat_poly(
    expr: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    if let Some(r) = eval_const_rat(expr) {
        return rp_const(r);
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(rp_const(Rat::zero())?, |acc, x| {
            rp_add(&acc, &expr_to_rat_poly(x, var, unit, denoms)?)
        }),
        Expr::Mul(xs) => xs.iter().try_fold(rp_const(Rat::one())?, |acc, x| {
            rp_mul(&acc, &expr_to_rat_poly(x, var, unit, denoms)?)
        }),
        Expr::Pow(b, e) => {
            let er = eval_const_rat(e)?;
            let ei = i32::try_from(er.is_integer().then(|| er.numer().to_i64()).flatten()?).ok()?;
            rp_pow(&expr_to_rat_poly(b, var, unit, denoms)?, ei, denoms)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            log_monomial_to_poly(&args[0], &args[1], var, unit, denoms)
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            log_monomial_to_poly(&args[0], &Expr::int(10), var, unit, denoms)
        }
        _ => None,
    }
}

fn log_b_of_product(
    expr: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    if let Some(pv) = const_base_primes(expr) {
        return rp_const(vec_ratio(&pv, unit)?);
    }
    match expr {
        Expr::Symbol(s) if s == var => rp_t(),
        Expr::Mul(xs) => xs.iter().try_fold(rp_const(Rat::zero())?, |acc, x| {
            rp_add(&acc, &log_b_of_product(x, var, unit, denoms)?)
        }),
        Expr::Pow(b, e) => {
            let lb = log_b_of_product(b, var, unit, denoms)?;
            let pe = expr_to_rat_poly(e, var, unit, denoms)?;
            rp_mul(&lb, &pe)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = rp_const(Rat::new(Int::one(), Int::from_i64(2)).ok()?)?;
            rp_mul(&half, &log_b_of_product(&args[0], var, unit, denoms)?)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_rat(&args[0])?
                .is_integer()
                .then(|| eval_const_rat(&args[0])?.numer().to_i64())
                .flatten()
                .filter(|&k| (2..=12).contains(&k))?;
            let inv = rp_const(Rat::new(Int::one(), Int::from_i64(n)).ok()?)?;
            rp_mul(&inv, &log_b_of_product(&args[1], var, unit, denoms)?)
        }
        _ => None,
    }
}

fn prime_vec_to_surd(vec: &PrimeVec) -> Option<QuadSurd> {
    let (mut rat_part, mut rad) = (Rat::one(), 1i64);
    for (&p, e) in vec {
        let den = e.denom().to_i64()?;
        if den != 1 && den != 2 {
            return None;
        }
        let floor_i = e.numer().checked_div_euclid(&e.denom()).ok()?.to_i64()?;
        let fi = i32::try_from(floor_i).ok()?;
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

fn prime_vec_to_rat(vec: &PrimeVec) -> Option<Rat> {
    let mut out = Rat::one();
    for (&p, e) in vec {
        if !e.is_integer() {
            return None;
        }
        let ei = i32::try_from(e.numer().to_i64()?).ok()?;
        if !(-8..=8).contains(&ei) {
            return None;
        }
        out = out
            .checked_mul(&Rat::from_i64(p).checked_pow(ei).ok()?)
            .ok()?;
    }
    Some(out)
}

fn prime_vec_pow_expr(unit: &PrimeVec, t: &QuadSurd) -> Option<Expr> {
    if t.b().is_zero()
        && let Some(scaled) = scale_vec(unit, t.a())
        && let Some(surd) = prime_vec_to_surd(&scaled)
    {
        return Some(surd.to_expr());
    }
    let base = prime_vec_to_rat(unit)?;
    let base_expr = if base.is_integer() {
        Expr::Int(base.numer())
    } else {
        Expr::Rat(base)
    };
    Some(Expr::pow(base_expr, t.to_expr()))
}

fn build_reduced_expr(var: &SymbolId, roots: &[Expr], even_sym: bool) -> Expr {
    if roots.len() == 1 && !even_sym {
        return Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), roots[0].clone());
    }
    let mut factors = Vec::new();
    let x = Expr::Symbol(var.clone());
    for r in roots {
        if even_sym {
            let sq = crate::canon::canon(&Expr::pow(r.clone(), Expr::int(2))).ok();
            if let Some(sq) = sq {
                factors.push(Expr::add(vec![
                    Expr::pow(x.clone(), Expr::int(2)),
                    Expr::mul(vec![Expr::int(-1), sq]),
                ]));
                continue;
            }
        }
        factors.push(Expr::add(vec![
            x.clone(),
            Expr::mul(vec![Expr::int(-1), r.clone()]),
        ]));
    }
    let lhs = if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    };
    Expr::rel(RelOp::Eq, lhs, Expr::int(0))
}

fn solve_for_base(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
) -> Option<LogPowerReduction> {
    let mut denoms = Vec::new();
    let diff = if let (Some(lp), Some(rp)) = (
        expr_to_rat_poly(left, var, unit, &mut denoms),
        expr_to_rat_poly(right, var, unit, &mut denoms),
    ) {
        rp_sub(&lp, &rp)?
    } else {
        denoms.clear();
        let lp = log_b_of_product(left, var, unit, &mut denoms)?;
        let rp = log_b_of_product(right, var, unit, &mut denoms)?;
        rp_sub(&lp, &rp)?
    };
    let (num, den) = diff;
    denoms.push(den);
    if num.is_zero() || num.degree().unwrap_or(0) == 0 {
        return None;
    }
    let t_roots = super::ineq_roots::roots_of(&num).ok()?;
    let even_sym = crate::ast::reflection::mirrors_log_equation(left, right, var, eval_const_rat)?;
    let mut x_roots: Vec<Expr> = Vec::new();
    for tr in t_roots {
        if denoms
            .iter()
            .any(|d| d.eval_surd(&tr).is_ok_and(|v| v.is_zero()))
        {
            continue;
        }
        if even_sym && !tr.b().is_zero() {
            return None;
        }
        let x_val = prime_vec_pow_expr(unit, &tr)?;
        if !x_roots.contains(&x_val) {
            x_roots.push(x_val);
        }
    }
    if x_roots.is_empty() {
        return None;
    }
    let reduced = build_reduced_expr(var, &x_roots, even_sym);
    let mut all_roots = Vec::new();
    for r in x_roots {
        if even_sym {
            let neg = crate::canon::canon(&Expr::mul(vec![Expr::int(-1), r.clone()])).ok()?;
            all_roots.push(neg);
        }
        all_roots.push(r);
    }
    Some(LogPowerReduction {
        roots: all_roots,
        reduced,
    })
}

fn split_zero_diff(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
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
    let neg_b = crate::canon::canon(&Expr::mul(vec![Expr::int(-1), b.clone()])).ok()?;
    Some((a.clone(), neg_b))
}

/// Reduces a power-log or variable-base/polynomial log equation into a factored algebraic equation.
pub(super) fn reduce_log_power(input: &Expr, var: &SymbolId) -> Option<LogPowerReduction> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return None;
    };
    let mut bases = Vec::new();
    collect_candidate_bases(input, &mut bases);
    let alt = split_zero_diff(left, right);
    for unit in &bases {
        if let Some(res) = solve_for_base(left, right, var, unit) {
            return Some(res);
        }
        if let Some((al, ar)) = &alt
            && let Some(res) = solve_for_base(al, ar, var, unit)
        {
            return Some(res);
        }
    }
    None
}
