//! Independent TCB atom normalization and linear log-sum merging.
//!
//! Zero `solver` / `canon::canon` / `poly::factor` imports.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::super::rational_eval;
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

fn peel_mul_arg_pow(xs: &[Expr], unit_pv: &PrimeVec) -> Option<(Rat, Expr, Rat, bool)> {
    let (mut c, mut rest) = (Rat::one(), Vec::new());
    for x in xs {
        if let Some(r) = eval_const_exp_rat(x, 0)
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
    let (c2, core, k, ev) = peel_arg_pow(&inner, unit_pv)?;
    Some((c.checked_mul(&c2).ok()?, core, k, ev))
}

fn peel_arg_pow(expr: &Expr, unit_pv: &PrimeVec) -> Option<(Rat, Expr, Rat, bool)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        let (c, core, k, ev) = peel_arg_pow(&args[0], unit_pv)?;
        if !ev {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            return Some((c, core, k.checked_mul(&half).ok()?, false));
        }
    }
    if let Expr::Func(FuncKind::Root, args) = expr
        && args.len() == 2
        && let Some(n) = eval_const_exp_rat(&args[0], 0)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
            .filter(|&n| (2..=6).contains(&n))
    {
        let (c, core, k, ev) = peel_arg_pow(&args[1], unit_pv)?;
        if !ev {
            let inv = Rat::new(Int::one(), Int::from_i64(n)).ok()?;
            return Some((c, core, k.checked_mul(&inv).ok()?, false));
        }
    }
    if let Expr::Pow(b, e) = expr
        && let Some(k) = eval_const_exp_rat(e, 0)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
            .filter(|&k| (-8..=8).contains(&k) && k != 0)
    {
        let (c, core, ki, ev) = peel_arg_pow(b, unit_pv)?;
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
        && let Some(res) = peel_mul_arg_pow(xs, unit_pv)
    {
        return Some(res);
    }
    Some((Rat::one(), expr.clone(), Rat::one(), false))
}

pub(super) fn norm_atom(
    expr: &Expr,
    var: &SymbolId,
    unit_pv: &PrimeVec,
) -> Option<(Rat, Expr, Rat, bool)> {
    let (c, core, k, ev) = peel_arg_pow(expr, unit_pv)?;
    if let Some((mut num, mut den)) = rational_eval::univariate_fraction(&core, &Expr::int(0), var)
    {
        if let Some(dc) = den.leading_coeff().cloned()
            && !dc.is_zero()
        {
            let inv_dc = Rat::one().checked_div(&dc).ok()?;
            num = num.checked_scale(&inv_dc).ok()?;
            den = den.checked_scale(&inv_dc).ok()?;
        }
        let mut c_out = c;
        if let Some(lc) = num.leading_coeff().cloned()
            && !lc.is_one()
            && is_commensurate(&lc, unit_pv)
        {
            num = num.checked_scale(&Rat::one().checked_div(&lc).ok()?).ok()?;
            c_out = c_out.checked_mul(&lc).ok()?;
        }
        let e = if den.degree().unwrap_or(0) == 0 && den.leading_coeff() == Some(&Rat::one()) {
            num.to_expr(var)
        } else {
            Expr::mul(vec![
                num.to_expr(var),
                Expr::pow(den.to_expr(var), Expr::int(-1)),
            ])
        };
        return Some((c_out, e, k, ev));
    }
    Some((c, core, k, ev))
}

type LinSpecLogs = (Vec<(Rat, Expr)>, Vec<Expr>);

fn collect_lin_spec_logs(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    unit_pv: &PrimeVec,
) -> Option<LinSpecLogs> {
    let mut terms = Vec::new();
    flatten_add_s(left, Rat::one(), &mut terms);
    flatten_add_s(right, Rat::from_i64(-1), &mut terms);
    let (mut lin, mut others) = (Vec::new(), Vec::new());
    for (s, t) in terms {
        if let Some((c, arg, base)) = scaled_const_log(&t, var)
            && let Some(r_b) = const_base_primes(&base).and_then(|bp| vec_ratio(&bp, unit_pv))
            && !r_b.is_zero()
            && rational_eval::univariate_fraction(&arg, &Expr::int(0), var).is_some()
        {
            lin.push((s.checked_mul(&c).ok()?.checked_div(&r_b).ok()?, arg));
        } else {
            others.push(if s.is_one() {
                t
            } else {
                Expr::mul(vec![rat_expr(&s), t])
            });
        }
    }
    Some((lin, others))
}

fn compute_lin_lcm_den(lin: &[(Rat, Expr)]) -> Option<i64> {
    let mut lcm_den = 1i64;
    for (w, _) in lin {
        let d = w.denom().to_i64()?;
        lcm_den = (lcm_den / gcd_i64(lcm_den, d)).checked_mul(d)?;
    }
    (lcm_den <= 4).then_some(lcm_den)
}

fn accum_lin_logs(
    lin: &[(Rat, Expr)],
    var: &SymbolId,
    lcm_den: i64,
    req_pos: &mut Vec<Expr>,
    extra_pos: &mut Vec<Expr>,
) -> Option<(UniPoly, UniPoly)> {
    let (mut num_acc, mut den_acc) = (UniPoly::one(), UniPoly::one());
    for (w, arg) in lin {
        req_pos.push(arg.clone());
        if !extra_pos.contains(arg) {
            extra_pos.push(arg.clone());
        }
        let (rn, rd) = rational_eval::univariate_fraction(arg, &Expr::int(0), var)?;
        let n_i = w
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?
            .numer()
            .to_i64()?;
        if n_i.unsigned_abs() > 6 {
            return None;
        }
        let exp = n_i.unsigned_abs() as u32;
        let (pn, pd) = (poly_pow(&rn, exp)?, poly_pow(&rd, exp)?);
        if n_i >= 0 {
            num_acc = num_acc.checked_mul(&pn).ok()?;
            den_acc = den_acc.checked_mul(&pd).ok()?;
        } else {
            num_acc = num_acc.checked_mul(&pd).ok()?;
            den_acc = den_acc.checked_mul(&pn).ok()?;
        }
    }
    Some((num_acc, den_acc))
}

pub(super) fn merge_linear_logs(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    unit_pv: &PrimeVec,
    unit_rat: &Rat,
    req_pos: &mut Vec<Expr>,
    extra_pos: &mut Vec<Expr>,
) -> Option<Expr> {
    let (lin, mut others) = collect_lin_spec_logs(left, right, var, unit_pv)?;
    if lin.len() < 2 {
        return None;
    }
    let lcm_den = compute_lin_lcm_den(&lin)?;
    let (num_acc, den_acc) = accum_lin_logs(&lin, var, lcm_den, req_pos, extra_pos)?;
    let g = poly_gcd(num_acc.clone(), den_acc.clone())?;
    let (mut rn, _) = num_acc.checked_div_rem(&g).ok()?;
    let (mut rd, _) = den_acc.checked_div_rem(&g).ok()?;
    if let Some(dc) = rd.leading_coeff().cloned()
        && !dc.is_zero()
    {
        let inv_dc = Rat::one().checked_div(&dc).ok()?;
        rn = rn.checked_scale(&inv_dc).ok()?;
        rd = rd.checked_scale(&inv_dc).ok()?;
    }
    let red_e = if rd.degree().unwrap_or(0) == 0 && rd.leading_coeff() == Some(&Rat::one()) {
        rn.to_expr(var)
    } else {
        Expr::mul(vec![
            rn.to_expr(var),
            Expr::pow(rd.to_expr(var), Expr::int(-1)),
        ])
    };
    let inv = Rat::new(Int::one(), Int::from_i64(lcm_den)).ok()?;
    others.push(Expr::mul(vec![
        rat_expr(&inv),
        Expr::func(FuncKind::Log, vec![red_e, rat_expr(unit_rat)]),
    ]));
    Some(Expr::add(others))
}

fn poly_gcd(mut a: UniPoly, mut b: UniPoly) -> Option<UniPoly> {
    while !b.is_zero() {
        let (_, r) = a.checked_div_rem(&b).ok()?;
        a = b;
        b = r;
    }
    if let Some(lc) = a.leading_coeff().cloned()
        && !lc.is_zero()
    {
        return a.checked_scale(&Rat::one().checked_div(&lc).ok()?).ok();
    }
    Some(UniPoly::one())
}

fn poly_pow(base: &UniPoly, exp: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base).ok()?;
    }
    Some(acc)
}

fn flatten_add_s(expr: &Expr, s: Rat, out: &mut Vec<(Rat, Expr)>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add_s(x, s.clone(), out)),
        _ => out.push((s, expr.clone())),
    }
}

fn scaled_const_log(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    if let Some((a, b)) = log_parts(expr)
        && !b.free_symbols().contains(var)
        && a.free_symbols().contains(var)
    {
        return Some((Rat::one(), a.clone(), b));
    }
    let Expr::Mul(xs) = expr else { return None };
    let (mut coeff, mut found) = (Rat::one(), None);
    for x in xs {
        if let Some(r) = eval_const_exp_rat(x, 0) {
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
