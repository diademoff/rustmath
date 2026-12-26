//! Atom normalization and linear log-sum GCD reduction for `ineq_log_atom`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_common::{
    const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::ineq_log_sum_parse::push_unique;
use super::super::poly_extract::{num_error, rat_expr};
use super::{PrimeVec, log_parts};

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn is_commensurate(r: &Rat, unit_pv: &PrimeVec) -> bool {
    r.is_positive()
        && (r.is_one()
            || rat_prime_vec(r)
                .and_then(|pv| vec_ratio(&pv, unit_pv))
                .is_some())
}

pub(super) fn unit_base_gt_one(base: &Expr) -> Option<(Rat, PrimeVec)> {
    let pv = const_base_primes(base)?;
    if pv.is_empty() {
        return None;
    }
    let mut lcm_den = 1i64;
    for r in pv.values() {
        let d = r.denom().to_i64()?;
        lcm_den = (lcm_den / gcd_i64(lcm_den, d)).checked_mul(d)?;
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
    let unit_rat = vec_to_const_rat(&unit)?;
    (unit_rat > Rat::one()).then_some((unit_rat, unit))
}

fn peel_mul_arg_power(xs: &[Expr], unit_pv: &PrimeVec) -> Option<(Rat, Expr, Rat, bool)> {
    let (mut c, mut rest) = (Rat::one(), Vec::new());
    for x in xs {
        if let Some(r) = eval_const_rat(x)
            && is_commensurate(&r, unit_pv)
        {
            c = c.checked_mul(&r).ok()?;
        } else {
            rest.push(x.clone());
        }
    }
    if c.is_one() || rest.is_empty() {
        return None;
    }
    let inner = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    let (c2, core, k, ev) = peel_arg_power(&inner, unit_pv)?;
    Some((c.checked_mul(&c2).ok()?, core, k, ev))
}

/// Returns `(const_factor, core, exponent, even_power_only)`.
fn peel_arg_power(expr: &Expr, unit_pv: &PrimeVec) -> Option<(Rat, Expr, Rat, bool)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        let (c, core, k, ev) = peel_arg_power(&args[0], unit_pv)?;
        if !ev {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            return Some((c, core, k.checked_mul(&half).ok()?, false));
        }
    }
    if let Expr::Func(FuncKind::Root, args) = expr
        && args.len() == 2
        && let Some(n) = eval_const_rat(&args[0])
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
            .filter(|&n| (2..=6).contains(&n))
    {
        let (c, core, k, ev) = peel_arg_power(&args[1], unit_pv)?;
        if !ev {
            let inv = Rat::new(Int::one(), Int::from_i64(n)).ok()?;
            return Some((c, core, k.checked_mul(&inv).ok()?, false));
        }
    }
    if let Expr::Pow(b, e) = expr
        && let Some(k) = eval_const_rat(e)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
            .filter(|&k| (-8..=8).contains(&k) && k != 0)
    {
        let (c, core, ki, ev) = peel_arg_power(b, unit_pv)?;
        let cp = if k > 0 {
            c.checked_pow(k as i32).ok()?
        } else {
            Rat::one()
                .checked_div(&c.checked_pow((-k) as i32).ok()?)
                .ok()?
        };
        return Some((
            cp,
            core,
            ki.checked_mul(&Rat::from_i64(k)).ok()?,
            ev || k % 2 == 0,
        ));
    }
    if let Expr::Mul(xs) = expr
        && let Some(res) = peel_mul_arg_power(xs, unit_pv)
    {
        return Some(res);
    }
    Some((Rat::one(), expr.clone(), Rat::one(), false))
}

fn rat_poly_expr(num: &UniPoly, den: &UniPoly, var: &SymbolId) -> Option<Expr> {
    if den.degree().unwrap_or(0) == 0 && den.leading_coeff() == Some(&Rat::one()) {
        Some(num.to_expr(var))
    } else {
        canon(&Expr::mul(vec![
            num.to_expr(var),
            Expr::pow(den.to_expr(var), Expr::int(-1)),
        ]))
        .ok()
    }
}

pub(super) fn normalize_atom(
    expr: &Expr,
    var: &SymbolId,
    unit_pv: &PrimeVec,
) -> Option<(Rat, Expr, Rat, bool)> {
    let (c, core, k, ev) = peel_arg_power(expr, unit_pv)?;
    if let Some(rf) = extract_rational(&core, var).ok().flatten() {
        let (mut num, mut den, mut c_out) = (rf.numer, rf.denom, c);
        if let Some(lc) = num.leading_coeff().cloned()
            && !lc.is_zero()
        {
            if !lc.is_one() && is_commensurate(&lc, unit_pv) {
                num = num.checked_scale(&Rat::one().checked_div(&lc).ok()?).ok()?;
                c_out = c_out.checked_mul(&lc).ok()?;
            } else if lc.is_negative()
                && den.degree().unwrap_or(0) == 0
                && den.leading_coeff().is_some_and(|d| d.is_negative())
            {
                num = num.checked_scale(&Rat::from_i64(-1)).ok()?;
                den = den.checked_scale(&Rat::from_i64(-1)).ok()?;
            }
        }
        return Some((c_out, rat_poly_expr(&num, &den, var)?, k, ev));
    }
    Some((c, canon(&core).ok()?, k, ev))
}

type LinLogsSplit = (Vec<(Rat, Expr)>, Vec<Expr>);

fn collect_lin_logs(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    unit_pv: &PrimeVec,
) -> Result<LinLogsSplit, Unsupported> {
    let mut terms = Vec::new();
    flatten_add_signed(left, Rat::one(), &mut terms);
    flatten_add_signed(right, Rat::from_i64(-1), &mut terms);
    let (mut lin, mut others) = (Vec::new(), Vec::new());
    for (s, t) in terms {
        if let Some((coeff, arg, base)) = scaled_const_base_log(&t, var)
            && let Some(r_b) = const_base_primes(&base).and_then(|bp| vec_ratio(&bp, unit_pv))
            && !r_b.is_zero()
            && extract_rational(&arg, var)?.is_some()
        {
            let w = s
                .checked_mul(&coeff)
                .map_err(num_error)?
                .checked_div(&r_b)
                .map_err(num_error)?;
            lin.push((w, arg));
        } else {
            others.push(if s.is_one() {
                t
            } else {
                Expr::mul(vec![rat_expr(&s), t])
            });
        }
    }
    Ok((lin, others))
}

fn poly_gcd(mut a: UniPoly, mut b: UniPoly) -> Result<UniPoly, Unsupported> {
    while !b.is_zero() {
        let (_, r) = a.checked_div_rem(&b)?;
        a = b;
        b = r;
    }
    if let Some(lc) = a.leading_coeff().cloned()
        && !lc.is_zero()
    {
        return a.checked_scale(&Rat::one().checked_div(&lc).map_err(num_error)?);
    }
    Ok(UniPoly::one())
}

fn compute_lin_lcm_den(lin: &[(Rat, Expr)]) -> Result<Option<i64>, Unsupported> {
    let mut lcm_den = 1i64;
    for (w, _) in lin {
        let Some(d) = w.denom().to_i64() else {
            return Ok(None);
        };
        lcm_den = (lcm_den / gcd_i64(lcm_den, d))
            .checked_mul(d)
            .ok_or(Unsupported::OutOfScope("overflow"))?;
    }
    Ok((lcm_den <= 4).then_some(lcm_den))
}

fn accumulate_lin_logs(
    lin: &[(Rat, Expr)],
    var: &SymbolId,
    lcm_den: i64,
    guards: &mut Vec<Constraint>,
    extra_pos: &mut Vec<Expr>,
) -> Result<Option<(UniPoly, UniPoly)>, Unsupported> {
    let (mut num_acc, mut den_acc) = (UniPoly::one(), UniPoly::one());
    for (w, arg) in lin {
        push_unique(guards, Constraint::positive(arg.clone()));
        if !extra_pos.contains(arg) {
            extra_pos.push(arg.clone());
        }
        let Some(rf) = extract_rational(arg, var)? else {
            return Ok(None);
        };
        let Some(n_i) = w
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()
            .and_then(|r| r.numer().to_i64())
        else {
            return Ok(None);
        };
        if n_i.unsigned_abs() > 6 {
            return Ok(None);
        }
        let exp = n_i.unsigned_abs() as u32;
        let (pn, pd) = (poly_pow(&rf.numer, exp)?, poly_pow(&rf.denom, exp)?);
        if n_i >= 0 {
            num_acc = num_acc.checked_mul(&pn)?;
            den_acc = den_acc.checked_mul(&pd)?;
        } else {
            num_acc = num_acc.checked_mul(&pd)?;
            den_acc = den_acc.checked_mul(&pn)?;
        }
    }
    Ok(Some((num_acc, den_acc)))
}

pub(super) fn simplify_linear_log_diff(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    unit_pv: &PrimeVec,
    unit_rat: &Rat,
    guards: &mut Vec<Constraint>,
    extra_pos: &mut Vec<Expr>,
) -> Result<Option<Expr>, Unsupported> {
    let (lin, mut others) = collect_lin_logs(left, right, var, unit_pv)?;
    if lin.len() < 2 {
        return Ok(None);
    }
    let Some(lcm_den) = compute_lin_lcm_den(&lin)? else {
        return Ok(None);
    };
    let Some((num_acc, den_acc)) = accumulate_lin_logs(&lin, var, lcm_den, guards, extra_pos)?
    else {
        return Ok(None);
    };
    let g = poly_gcd(num_acc.clone(), den_acc.clone())?;
    let (mut rn, _) = num_acc.checked_div_rem(&g)?;
    let (mut rd, _) = den_acc.checked_div_rem(&g)?;
    if let Some(dc) = rd.leading_coeff().cloned()
        && !dc.is_zero()
    {
        let inv_dc = Rat::one().checked_div(&dc).map_err(num_error)?;
        rn = rn.checked_scale(&inv_dc)?;
        rd = rd.checked_scale(&inv_dc)?;
    }
    let Some(red_e) = rat_poly_expr(&rn, &rd, var) else {
        return Ok(None);
    };
    let inv = Rat::new(Int::one(), Int::from_i64(lcm_den)).map_err(num_error)?;
    others.push(Expr::mul(vec![
        rat_expr(&inv),
        Expr::func(FuncKind::Log, vec![red_e, rat_expr(unit_rat)]),
    ]));
    Ok(Some(Expr::add(others)))
}

fn poly_pow(base: &UniPoly, exp: u32) -> Result<UniPoly, Unsupported> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
    }
    Ok(acc)
}

fn flatten_add_signed(expr: &Expr, scale: Rat, out: &mut Vec<(Rat, Expr)>) {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .for_each(|x| flatten_add_signed(x, scale.clone(), out)),
        _ => out.push((scale, expr.clone())),
    }
}

fn scaled_const_base_log(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    if let Some((a, b)) = log_parts(expr)
        && !b.free_symbols().contains(var)
        && a.free_symbols().contains(var)
    {
        return Some((Rat::one(), a.clone(), b));
    }
    let Expr::Mul(xs) = expr else { return None };
    let (mut coeff, mut found) = (Rat::one(), None);
    for x in xs {
        if let Some(r) = eval_const_rat(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some((a, b)) = log_parts(x)
            && !b.free_symbols().contains(var)
            && a.free_symbols().contains(var)
        {
            found = Some((a.clone(), b));
        } else {
            return None;
        }
    }
    let (a, b) = found?;
    Some((coeff, a, b))
}
