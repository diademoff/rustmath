//! Extended TCB verification for v4.3.0 exponential equations: symbolic log-target solving
//! and conjugate-surd base equations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{
    add_scaled_vec, const_base_primes, eval_const_exp_rat, flatten_mul_expr, rat_expr,
    rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::{eval, exact_eval, interval_roots};
use super::{PrimeVec, Slot, affine_expr, align_exp, entries_to_unipoly, ext2, lcm_i64};

pub(super) fn affine_log_sign(c0: &Rat, c1: &Rat, base: &Rat, t: &QuadSurd) -> Option<Ordering> {
    if c1.is_zero() {
        return Some(c0.cmp(&Rat::zero()));
    }
    if *base <= Rat::one() || t.sign_real().ok()? != Ordering::Greater {
        return None;
    }
    let q = c0.neg_val().checked_div(c1).ok()?;
    let (num, den) = (
        i32::try_from(q.numer().to_i64()?).ok()?,
        u32::try_from(q.denom().to_i64()?).ok()?,
    );
    if num.unsigned_abs() > 8 || den == 0 || den > 4 {
        return None;
    }
    let ord = t
        .checked_pow(den)
        .ok()?
        .cmp_real(&QuadSurd::from_rat(&base.checked_pow(num).ok()?))
        .ok()?;
    Some(if c1.is_positive() { ord } else { ord.reverse() })
}

fn surd_prime_vec(t: &QuadSurd) -> Option<PrimeVec> {
    if t.b().is_zero() {
        return rat_prime_vec(t.a());
    }
    if !t.a().is_zero() || !t.b().is_positive() {
        return None;
    }
    let mut p = rat_prime_vec(t.b())?;
    add_scaled_vec(
        &mut p,
        &rat_prime_vec(&Rat::from_int(t.d().clone()))?,
        &Rat::new(Int::one(), Int::from_i64(2)).ok()?,
    )?;
    Some(p)
}

pub(super) fn solve_t(
    slot: &Slot,
    unit: &PrimeVec,
    t: &QuadSurd,
    delta: &Rat,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if let Some(k) = surd_prime_vec(t).and_then(|pv| vec_ratio(&pv, unit)) {
        return solve_slot_rat(slot, &k.checked_add(delta).ok()?, var);
    }
    let (base, eff_t) = match vec_to_const_rat(unit) {
        Some(b) => (b, t.clone()),
        None => (
            vec_to_const_rat(&scale_vec(unit, &Rat::from_i64(2))?)?,
            t.checked_pow(2).ok()?,
        ),
    };
    let be = rat_expr(&base);
    let log_t = if be == Expr::int(10) {
        Expr::log10(eff_t.to_expr())
    } else {
        Expr::log(eff_t.to_expr(), be)
    };
    let target = affine_expr(delta, &Rat::one(), log_t.clone());
    match slot {
        Slot::Poly(p) if p.degree() == Some(1) => {
            let inv = p.coeff(1).checked_recip().ok()?;
            Some(vec![affine_expr(
                &p.coeff(0).neg_val().checked_mul(&inv).ok()?,
                &inv,
                target,
            )])
        }
        Slot::Poly(p) if p.degree() == Some(2) => solve_t_poly2(p, &base, &eff_t, delta, log_t),
        Slot::Rat(n, d) if n.degree().unwrap_or(0) <= 1 && d.degree() == Some(1) => {
            solve_t_rat(n, d, &base, &eff_t, delta, target)
        }
        Slot::Opaque(Expr::Func(FuncKind::Sqrt, a)) if a.len() == 1 => {
            solve_t_sqrt(&a[0], &base, &eff_t, delta, target, var)
        }
        _ => None,
    }
}

fn solve_t_poly2(
    p: &UniPoly,
    base: &Rat,
    eff_t: &QuadSurd,
    delta: &Rat,
    log_t: Expr,
) -> Option<Vec<Expr>> {
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    let fa = Rat::from_i64(4).checked_mul(&a).ok()?;
    let c0 = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(&fa.checked_mul(&c).ok()?)
        .ok()?
        .checked_add(&fa.checked_mul(delta).ok()?)
        .ok()?;
    let sh = b
        .neg_val()
        .checked_div(&Rat::from_i64(2).checked_mul(&a).ok()?)
        .ok()?;
    match affine_log_sign(&c0, &fa, base, eff_t)? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => Some(vec![rat_expr(&sh)]),
        Ordering::Greater => {
            let fa2 = fa.checked_mul(&a).ok()?;
            let rad = Expr::func(
                FuncKind::Sqrt,
                vec![affine_expr(
                    &c0.checked_div(&fa2).ok()?,
                    &fa.checked_div(&fa2).ok()?,
                    log_t,
                )],
            );
            Some(vec![
                affine_expr(&sh, &Rat::from_i64(-1), rad.clone()),
                affine_expr(&sh, &Rat::one(), rad),
            ])
        }
    }
}

fn solve_t_rat(
    n: &UniPoly,
    d: &UniPoly,
    base: &Rat,
    eff_t: &QuadSurd,
    delta: &Rat,
    target: Expr,
) -> Option<Vec<Expr>> {
    let (p, q, r, s) = (n.coeff(1), n.coeff(0), d.coeff(1), d.coeff(0));
    if affine_log_sign(
        &r.checked_mul(delta).ok()?.checked_sub(&p).ok()?,
        &r,
        base,
        eff_t,
    )? == Ordering::Equal
    {
        return Some(Vec::new());
    }
    let num = if s.is_zero() {
        rat_expr(&q)
    } else {
        affine_expr(&q, &s.neg_val(), target.clone())
    };
    Some(vec![Expr::mul(vec![
        num,
        Expr::pow(affine_expr(&p.neg_val(), &r, target), Expr::int(-1)),
    ])])
}

fn solve_t_sqrt(
    inner: &Expr,
    base: &Rat,
    eff_t: &QuadSurd,
    delta: &Rat,
    target: Expr,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if affine_log_sign(delta, &Rat::one(), base, eff_t)? == Ordering::Less {
        return Some(Vec::new());
    }
    let p = UniPoly::from_expr(inner, var).ok()??;
    let inv = (p.degree() == Some(1))
        .then(|| p.coeff(1).checked_recip().ok())
        .flatten()?;
    Some(vec![affine_expr(
        &p.coeff(0).neg_val().checked_mul(&inv).ok()?,
        &inv,
        Expr::pow(target, Expr::int(2)),
    )])
}

fn solve_slot_rat(slot: &Slot, k: &Rat, var: &SymbolId) -> Option<Vec<Expr>> {
    match slot {
        Slot::Poly(p) => Some(
            interval_roots::roots_of(&p.checked_sub(&UniPoly::constant(k.clone())).ok()?)?
                .into_iter()
                .map(|s| s.to_expr())
                .collect(),
        ),
        Slot::Rat(n, d) => Some(
            interval_roots::roots_of(&n.checked_sub(&d.checked_scale(k).ok()?).ok()?)?
                .into_iter()
                .filter(|r| !d.eval_surd(r).is_ok_and(|v| v.is_zero()))
                .map(|s| s.to_expr())
                .collect(),
        ),
        Slot::Opaque(Expr::Func(FuncKind::Sqrt, a)) if a.len() == 1 => {
            if k.is_negative() {
                return Some(Vec::new());
            }
            let p = UniPoly::from_expr(&a[0], var).ok()??;
            Some(
                interval_roots::roots_of(
                    &p.checked_sub(&UniPoly::constant(k.checked_mul(k).ok()?))
                        .ok()?,
                )?
                .into_iter()
                .map(|s| s.to_expr())
                .collect(),
            )
        }
        _ => None,
    }
}

pub(super) fn extract_scaled_pow(
    term: &Expr,
    scale: Rat,
    var: &SymbolId,
) -> Option<(Rat, Option<(Expr, Expr)>)> {
    let (mut fs, mut c, mut pow) = (Vec::new(), scale, None);
    flatten_mul_expr(term, &mut fs);
    for f in fs {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            c = c.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((*b, *e));
        } else {
            return None;
        }
    }
    Some((c, pow))
}

fn surd_int_log(val: &QuadSurd, alpha: &QuadSurd) -> Option<i64> {
    let (one, mut pw) = (eval::one_surd(), eval::one_surd());
    for m in 0..=8i64 {
        if *val == pw {
            return Some(m);
        }
        if m > 0 && val.checked_mul(&pw).ok().as_ref() == Some(&one) {
            return Some(-m);
        }
        pw = pw.checked_mul(alpha).ok()?;
    }
    None
}

fn parse_surd_term(
    term: &Expr,
    scale: Rat,
    var: &SymbolId,
    slot: &mut Option<Slot>,
    one: &QuadSurd,
) -> Option<(Rat, QuadSurd, PrimeVec, Rat)> {
    let (c, pow) = extract_scaled_pow(term, scale, var)?;
    let Some((base, exp)) = pow else {
        return Some((c, one.clone(), BTreeMap::new(), Rat::zero()));
    };
    let (sl, sh) = align_exp(&exp, var, slot)?;
    if !sh.is_zero() {
        return None;
    }
    if let Some(bp) = const_base_primes(&base) {
        return Some((c, one.clone(), scale_vec(&bp, &sl)?, Rat::zero()));
    }
    let (sv, bp) = match &base {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (
            exact_eval::constant_expr_value(&a[0])?,
            Rat::new(Int::one(), Int::from_i64(2)).ok()?,
        ),
        _ => (exact_eval::constant_expr_value(&base)?, Rat::one()),
    };
    let norm = (sv.sign_real().ok() == Some(Ordering::Greater) && !sv.b().is_zero())
        .then(|| {
            sv.a()
                .checked_mul(sv.a())
                .ok()?
                .checked_sub(
                    &sv.b()
                        .checked_mul(sv.b())
                        .ok()?
                        .checked_mul(&Rat::from_int(sv.d().clone()))
                        .ok()?,
                )
                .ok()
        })
        .flatten()?;
    let k = norm
        .is_positive()
        .then(|| norm.checked_exact_sqrt().ok().flatten())
        .flatten()?;
    let eff = sl.checked_mul(&bp).ok()?;
    let kp = if k.is_one() {
        BTreeMap::new()
    } else {
        scale_vec(&rat_prime_vec(&k)?, &eff)?
    };
    Some((c, sv.checked_div(&QuadSurd::from_rat(&k)).ok()?, kp, eff))
}

pub(super) fn derive_surd_base(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    alpha_e: &Expr,
) -> Option<Vec<Expr>> {
    let (alpha, one) = (exact_eval::constant_expr_value(alpha_e)?, eval::one_surd());
    if alpha.b().is_zero() || alpha.cmp_real(&one).ok()? != Ordering::Greater {
        return None;
    }
    let mut raw = Vec::new();
    ext2::flatten_add_signed(left, Rat::one(), &mut raw);
    ext2::flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    let (mut slot, mut ref_k, mut lcm, mut items) = (None, None::<PrimeVec>, 1i64, Vec::new());
    for (s, term) in raw {
        let (c, us, kp, ef) = parse_surd_term(&term, s, var, &mut slot, &one)?;
        if ref_k.as_ref().is_some_and(|rk| *rk != kp) {
            return None;
        }
        ref_k = Some(kp);
        let r = ef
            .checked_mul(&Rat::from_i64(if us == one {
                0
            } else {
                surd_int_log(&us, &alpha)?
            }))
            .ok()?;
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 6 {
            return None;
        }
        items.push((c, r));
    }
    eval_surd_roots(&slot?, &alpha, lcm, items, var)
}

fn eval_surd_roots(
    slot: &Slot,
    alpha: &QuadSurd,
    lcm: i64,
    items: Vec<(Rat, Rat)>,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    let step = Rat::new(Int::one(), Int::from_i64(lcm)).ok()?;
    let entries: Vec<(i64, Rat)> = items
        .into_iter()
        .map(|(c, r)| {
            Some((
                r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?,
                c,
            ))
        })
        .collect::<Option<_>>()?;
    let mut out = Vec::new();
    for t in interval_roots::roots_of(&entries_to_unipoly(&entries)?)? {
        if t.sign_real().ok() != Some(Ordering::Greater) {
            continue;
        }
        if let Some(m) = surd_int_log(&t, alpha).map(Rat::from_i64).or_else(|| {
            Rat::new(
                Int::from_i64(surd_int_log(&t.checked_pow(2).ok()?, alpha)?),
                Int::from_i64(2),
            )
            .ok()
        }) {
            out.extend(solve_slot_rat(slot, &m.checked_div(&step).ok()?, var)?);
        } else if let Slot::Poly(p) = slot
            && p.degree() == Some(1)
        {
            out.push(affine_expr(
                &p.coeff(0).neg_val().checked_div(&p.coeff(1)).ok()?,
                &p.coeff(1).checked_mul(&step).ok()?.checked_recip().ok()?,
                Expr::log(t.to_expr(), alpha.to_expr()),
            ));
        } else {
            return None;
        }
    }
    Some(out)
}
