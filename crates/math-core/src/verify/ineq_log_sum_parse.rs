//! Independent TCB parser for sign rationalization of reducible-base log sums and factors.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::rational_eval;

pub(super) const MAX_DEG: usize = 10;
type PrimeVec = BTreeMap<i64, Rat>;

pub(super) struct FactorSign {
    pub(super) sign_poly: UniPoly,
    pub(super) pos_polys: Vec<UniPoly>,
    pub(super) nonneg_polys: Vec<UniPoly>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) req_pos: Vec<Expr>,
    pub(super) req_nonneg: Vec<Expr>,
    pub(super) req_neq: Vec<Expr>,
}

pub(super) fn has_var_log(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Log10, args) => {
            args.iter().any(|a| a.free_symbols().contains(var))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().any(|x| has_var_log(x, var)),
        Expr::Pow(b, e) => has_var_log(b, var) || has_var_log(e, var),
        Expr::Rel(_, a, b) => has_var_log(a, var) || has_var_log(b, var),
        _ => false,
    }
}

pub(super) fn rat_factor(expr: &Expr, var: &SymbolId) -> Option<FactorSign> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && !has_var_log(&args[0], var)
    {
        return rat_sqrt_factor(&args[0], var);
    }
    if !has_var_log(expr, var) {
        let (num, den) = rational_eval::univariate_fraction(expr, &Expr::int(0), var)?;
        let sign_poly = num.checked_mul(&den).ok()?;
        if sign_poly.degree().unwrap_or(0) > MAX_DEG {
            return None;
        }
        let mut neq_polys = Vec::new();
        if den.degree().unwrap_or(0) > 0 {
            neq_polys.push(den);
        }
        return Some(FactorSign {
            sign_poly,
            pos_polys: Vec::new(),
            nonneg_polys: Vec::new(),
            neq_polys,
            req_pos: Vec::new(),
            req_nonneg: Vec::new(),
            req_neq: Vec::new(),
        });
    }
    rat_log_sum(expr, var)
}

fn rat_sqrt_factor(radicand: &Expr, var: &SymbolId) -> Option<FactorSign> {
    let (num, den) = rational_eval::univariate_fraction(radicand, &Expr::int(0), var)?;
    let sign_poly = num.checked_mul(&den).ok()?;
    if sign_poly.degree().unwrap_or(0) > MAX_DEG {
        return None;
    }
    if !radicand.free_symbols().contains(var) {
        let ok = !den.is_zero() && sign_poly.leading_coeff().is_none_or(|c| !c.is_negative());
        return ok.then_some(FactorSign {
            sign_poly,
            pos_polys: Vec::new(),
            nonneg_polys: Vec::new(),
            neq_polys: Vec::new(),
            req_pos: Vec::new(),
            req_nonneg: Vec::new(),
            req_neq: Vec::new(),
        });
    }
    let mut neq_polys = Vec::new();
    if den.degree().unwrap_or(0) > 0 {
        neq_polys.push(den);
    }
    Some(FactorSign {
        sign_poly: sign_poly.clone(),
        pos_polys: Vec::new(),
        nonneg_polys: vec![sign_poly],
        neq_polys,
        req_pos: Vec::new(),
        req_nonneg: vec![radicand.clone()],
        req_neq: Vec::new(),
    })
}

fn flatten_logs(
    expr: &Expr,
    scale: &Rat,
    const_sum: &mut Rat,
    logs: &mut Vec<(Rat, Expr, Expr)>,
) -> Option<()> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        *const_sum = const_sum.checked_add(&scale.checked_mul(&r).ok()?).ok()?;
        return Some(());
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|x| flatten_logs(x, scale, const_sum, logs)),
        Expr::Mul(xs) => {
            let (mut s, mut rest) = (scale.clone(), Vec::new());
            for x in xs {
                if let Some(r) = eval_const_exp_rat(x, 0) {
                    s = s.checked_mul(&r).ok()?;
                } else {
                    rest.push(x);
                }
            }
            if rest.is_empty() {
                *const_sum = const_sum.checked_add(&s).ok()?;
                return Some(());
            }
            let [single] = rest.as_slice() else {
                return None;
            };
            flatten_logs(single, &s, const_sum, logs)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            logs.push((scale.clone(), args[0].clone(), args[1].clone()));
            Some(())
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            logs.push((scale.clone(), args[0].clone(), Expr::int(10)));
            Some(())
        }
        _ => None,
    }
}

fn unit_base_gt_one(base: &Expr) -> Option<PrimeVec> {
    let pv = const_base_primes(base)?;
    if pv.is_empty() {
        return None;
    }
    let mut lcm_den = 1i64;
    for r in pv.values() {
        lcm_den = lcm_i64(lcm_den, r.denom().to_i64()?)?;
    }
    let (mut ints, mut g) = (Vec::with_capacity(pv.len()), 0i64);
    for (&p, r) in &pv {
        let v = r
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?
            .numer()
            .to_i64()?;
        g = gcd_i64(g, v.abs());
        ints.push((p, v));
    }
    if g <= 0 {
        return None;
    }
    let (mut unit, mut log_val) = (BTreeMap::new(), 0.0f64);
    for (p, v) in ints {
        let e = v / g;
        log_val += (e as f64) * (p as f64).ln();
        unit.insert(p, Rat::from_i64(e));
    }
    if log_val.abs() < 1e-12 {
        return None;
    }
    if log_val < 0.0 {
        unit = scale_vec(&unit, &Rat::from_i64(-1))?;
    }
    Some(unit)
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

pub(super) fn rat_log_sum(expr: &Expr, var: &SymbolId) -> Option<FactorSign> {
    let (mut const_sum, mut logs) = (Rat::zero(), Vec::new());
    flatten_logs(expr, &Rat::one(), &mut const_sum, &mut logs)?;
    if logs.is_empty() {
        return None;
    }
    let unit = unit_base_gt_one(&logs[0].2)?;
    let (mut weights, mut lcm_den, mut req_pos) =
        (Vec::with_capacity(logs.len()), 1i64, Vec::new());
    for (c, arg, base) in &logs {
        let r_b = vec_ratio(&const_base_primes(base)?, &unit)?;
        if r_b.is_zero() {
            return None;
        }
        let (inner, mult) = if let Expr::Func(FuncKind::Sqrt, a) = arg
            && a.len() == 1
        {
            (a[0].clone(), Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        } else {
            (arg.clone(), Rat::one())
        };
        if arg.free_symbols().contains(var) {
            req_pos.push(arg.clone());
        }
        let w = c.checked_mul(&mult).ok()?.checked_div(&r_b).ok()?;
        lcm_den = lcm_i64(lcm_den, w.denom().to_i64()?)?;
        weights.push((w, inner));
    }
    let rhs_const = vec_to_const_rat(&scale_vec(
        &unit,
        &const_sum
            .neg_val()
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?,
    )?)?;
    build_log_sign_poly(&weights, lcm_den, &rhs_const, req_pos, var)
}

fn build_log_sign_poly(
    weights: &[(Rat, Expr)],
    lcm_den: i64,
    rhs_const: &Rat,
    req_pos: Vec<Expr>,
    var: &SymbolId,
) -> Option<FactorSign> {
    let one = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    let (mut pos_p, mut neg_p, mut neg_sign) = (
        one.clone(),
        UniPoly::from_coeffs(vec![rhs_const.clone()]).ok()?,
        one,
    );
    let (mut pos_polys, mut neq_polys) = (Vec::new(), Vec::new());
    for (w, arg) in weights {
        let n = w
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?
            .numer()
            .to_i64()?;
        if n == 0 || n.abs() > 4 {
            return None;
        }
        let (num, den) = rational_eval::univariate_fraction(arg, &Expr::int(0), var)?;
        if arg.free_symbols().contains(var) {
            pos_polys.push(num.checked_mul(&den).ok()?);
        }
        if den.degree().unwrap_or(0) > 0 {
            neq_polys.push(den.clone());
        }
        accum_log_factor(&num, &den, n, &mut pos_p, &mut neg_p, &mut neg_sign)?;
    }
    let sign_poly = pos_p
        .checked_sub(&neg_p)
        .ok()?
        .checked_mul(&neg_sign)
        .ok()?;
    (sign_poly.degree().unwrap_or(0) <= MAX_DEG).then_some(FactorSign {
        sign_poly,
        pos_polys,
        nonneg_polys: Vec::new(),
        neq_polys,
        req_pos,
        req_nonneg: Vec::new(),
        req_neq: Vec::new(),
    })
}

fn accum_log_factor(
    num: &UniPoly,
    den: &UniPoly,
    n: i64,
    pos_p: &mut UniPoly,
    neg_p: &mut UniPoly,
    neg_sign: &mut UniPoly,
) -> Option<()> {
    let mag = usize::try_from(n.unsigned_abs()).ok()?;
    let (pn, pd) = (poly_pow(num, mag)?, poly_pow(den, mag)?);
    if n > 0 {
        *pos_p = pos_p.checked_mul(&pn).ok()?;
        *neg_p = neg_p.checked_mul(&pd).ok()?;
    } else {
        *neg_p = neg_p.checked_mul(&pn).ok()?;
        *pos_p = pos_p.checked_mul(&pd).ok()?;
    }
    // In the log domain `num * den > 0`, `num` and `den` share the same sign, so `den` suffices.
    if mag % 2 == 1 {
        if den.degree().unwrap_or(0) > 0 {
            *neg_sign = neg_sign.checked_mul(den).ok()?;
        } else if den.leading_coeff().is_some_and(Rat::is_negative) {
            *neg_sign = neg_sign
                .checked_mul(&UniPoly::constant(Rat::from_i64(-1)))
                .ok()?;
        }
    }
    (pos_p.degree().unwrap_or(0) <= MAX_DEG && neg_p.degree().unwrap_or(0) <= MAX_DEG).then_some(())
}

fn poly_pow(p: &UniPoly, k: usize) -> Option<UniPoly> {
    let mut acc = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    for _ in 0..k {
        acc = acc.checked_mul(p).ok()?;
    }
    Some(acc)
}
