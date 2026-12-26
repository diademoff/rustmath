//! Prime-vector evaluation, shift collection, and log-target root lifting for `exp_eq_v43_helpers`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Answer, Expr, FuncKind, Opts, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_common::{
    add_scaled_vec, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::poly_extract::rat_expr;
use super::{
    ExpSlot, PrimeVec, PvCtx, PvFrac, PvPoly, affine_expr, align_exponent, base_primes,
    prime_vec_gt_one, pv_const, pv_frac_add, pv_frac_pow, pv_mul_poly,
};

pub(crate) fn align_opaque_exp(
    exp: &Expr,
    var: &SymbolId,
    shared: &mut Option<ExpSlot>,
) -> Option<(Rat, Rat)> {
    let c = canon(exp).ok()?;
    let (mut shift, mut vars) = (Rat::zero(), Vec::new());
    for item in match &c {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    } {
        if let Some(r) = eval_const_rat(item) {
            shift = shift.checked_add(&r).ok()?;
        } else if item.free_symbols().contains(var) {
            vars.push(item.clone());
        } else {
            return None;
        }
    }
    let core_e = match vars.len() {
        0 => return Some((Rat::zero(), shift)),
        1 => vars.remove(0),
        _ => Expr::add(vars),
    };
    let (slope, core) = match &core_e {
        Expr::Mul(xs) => {
            let (mut k, mut rest) = (Rat::one(), Vec::new());
            for x in xs {
                if let Some(r) = eval_const_rat(x) {
                    k = k.checked_mul(&r).ok()?;
                } else {
                    rest.push(x.clone());
                }
            }
            (
                k,
                canon(&if rest.len() == 1 {
                    rest.remove(0)
                } else {
                    Expr::mul(rest)
                })
                .ok()?,
            )
        }
        _ => (Rat::one(), core_e),
    };
    match shared {
        Some(ExpSlot::Opaque(prev)) if *prev == core => Some((slope, shift)),
        None => {
            *shared = Some(ExpSlot::Opaque(core));
            Some((slope, shift))
        }
        _ => None,
    }
}

pub(crate) fn parse_pv_frac(expr: &Expr, ctx: &mut PvCtx<'_>) -> Option<PvFrac> {
    if let Some(r) = eval_const_rat(expr) {
        return Some((pv_const(r), pv_const(Rat::one())));
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_fold((BTreeMap::new(), pv_const(Rat::one())), |a, x| {
                pv_frac_add(&a, &parse_pv_frac(x, ctx)?, 1)
            }),
        Expr::Mul(xs) => {
            xs.iter()
                .try_fold((pv_const(Rat::one()), pv_const(Rat::one())), |a, x| {
                    let (nx, dx) = parse_pv_frac(x, ctx)?;
                    Some((pv_mul_poly(&a.0, &nx)?, pv_mul_poly(&a.1, &dx)?))
                })
        }
        Expr::Pow(b, e) if e.free_symbols().contains(ctx.var) => {
            let (base, exp) = match b.as_ref() {
                Expr::Pow(ib, ie) => (
                    ib.as_ref(),
                    Expr::mul(vec![ie.as_ref().clone(), e.as_ref().clone()]),
                ),
                _ => (b.as_ref(), e.as_ref().clone()),
            };
            let bp = base_primes(base)?;
            let (slope, shift) = align_exponent(&exp, ctx.var, &mut ctx.shared, &mut ctx.guards)?;
            let eff = shift
                .checked_add(&slope.checked_mul(ctx.delta).ok()?)
                .ok()?;
            let coeff = if eff.is_zero() {
                Rat::one()
            } else {
                vec_to_const_rat(&scale_vec(&bp, &eff)?)?
            };
            Some((
                BTreeMap::from([(scale_vec(&bp, &slope)?, coeff)]),
                pv_const(Rat::one()),
            ))
        }
        Expr::Pow(b, e) => {
            let ei = eval_const_rat(e)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|n| i32::try_from(n).ok())?;
            let bf = parse_pv_frac(b, ctx)?;
            if ei < 0 {
                ctx.den_polys.push(bf.0.clone());
            }
            pv_frac_pow(&bf, ei)
        }
        _ => None,
    }
}

pub(crate) fn collect_shift_deltas(expr: &Expr, var: &SymbolId, out: &mut Vec<Rat>) {
    if out.len() >= 5 {
        return;
    }
    if let Expr::Pow(b, e) = expr
        && e.free_symbols().contains(var)
        && b.free_symbols().is_empty()
    {
        let (mut sh, mut g) = (None, Vec::new());
        if let Some((slope, shift)) = align_exponent(e, var, &mut sh, &mut g)
            && !slope.is_zero()
            && !shift.is_integer()
            && let Ok(d) = shift.neg_val().checked_div(&slope)
            && !out.contains(&d)
        {
            out.push(d);
        }
        return;
    }
    let _ = expr.any_child(|c| {
        collect_shift_deltas(c, var, out);
        false
    });
}

fn pv_eval_rel(
    poly: &PvPoly,
    origin: &PrimeVec,
    unit: &PrimeVec,
    t: &QuadSurd,
) -> Option<QuadSurd> {
    let mut acc = QuadSurd::from_rat(&Rat::zero());
    for (k, c) in poly {
        let mut diff = k.clone();
        add_scaled_vec(&mut diff, origin, &Rat::from_i64(-1))?;
        let r = vec_ratio(&diff, unit)?;
        let deg = i32::try_from(r.is_integer().then(|| r.numer().to_i64()).flatten()?).ok()?;
        if !(-8..=8).contains(&deg) {
            return None;
        }
        let mag = t.checked_pow(deg.unsigned_abs()).ok()?;
        let pw = if deg < 0 {
            QuadSurd::from_rat(&Rat::one()).checked_div(&mag).ok()?
        } else {
            mag
        };
        acc = acc
            .checked_add(&QuadSurd::from_rat(c).checked_mul(&pw).ok()?)
            .ok()?;
    }
    Some(acc)
}

pub(crate) fn eval_pv_sign_at(poly: &PvPoly, unit: &PrimeVec, t: &QuadSurd) -> Option<Ordering> {
    if poly.is_empty() {
        return Some(Ordering::Equal);
    }
    if poly.len() == 1 {
        return Some(poly.values().next()?.cmp(&Rat::zero()));
    }
    pv_eval_rel(poly, poly.keys().next()?, unit, t)?
        .sign_real()
        .ok()
}

pub(crate) fn pv_nonzero_at(poly: &PvPoly, unit: &PrimeVec, t: &QuadSurd) -> Option<bool> {
    if poly.is_empty() {
        return Some(false);
    }
    if poly.values().all(Rat::is_positive) || poly.values().all(Rat::is_negative) {
        return Some(true);
    }
    if let Some(o) = eval_pv_sign_at(poly, unit, t) {
        return Some(o != Ordering::Equal);
    }
    let c0 = QuadSurd::from_rat(poly.get(&BTreeMap::new())?);
    let rest: PvPoly = poly
        .iter()
        .filter(|(k, _)| !k.is_empty())
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let base_k = rest.keys().next()?;
    let rc = pv_eval_rel(&rest, base_k, unit, t)?;
    let (s0, sr) = (c0.sign_real().ok()?, rc.sign_real().ok()?);
    if s0 == sr && s0 != Ordering::Equal {
        return Some(true);
    }
    let t_lt_1 = t.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok()? == Ordering::Less;
    if prime_vec_gt_one(base_k)? == t_lt_1 {
        let s1 = c0.checked_add(&rc).ok()?.sign_real().ok()?;
        if s0 == s1 && s0 != Ordering::Equal {
            return Some(true);
        }
    }
    None
}

pub(crate) fn top_den_nonzero_log(den: &Expr, var: &SymbolId, root: &Expr) -> Option<bool> {
    let (b_rat, t_val) = match root {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => (
            eval_const_rat(&a[1])?,
            QuadSurd::try_from_expr(&a[0]).ok()??,
        ),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            (Rat::from_i64(10), QuadSurd::try_from_expr(&a[0]).ok()??)
        }
        _ => return None,
    };
    let zero = Rat::zero();
    let mut ctx = PvCtx {
        var,
        delta: &zero,
        shared: None,
        guards: Vec::new(),
        den_polys: Vec::new(),
    };
    let (dp, dd) = parse_pv_frac(den, &mut ctx)?;
    if !dp.is_empty()
        && !dd.is_empty()
        && (dp.values().all(Rat::is_positive) || dp.values().all(Rat::is_negative))
    {
        return Some(true);
    }
    if !matches!(&ctx.shared, Some(ExpSlot::Poly(p)) if p.degree() == Some(1) && p.coeff(1).is_one() && p.coeff(0).is_zero())
    {
        return None;
    }
    let c0 = dp.get(&BTreeMap::new())?;
    let (k, c1) = (dp.len() == 2)
        .then(|| dp.iter().find(|(k, _)| !k.is_empty()))
        .flatten()?;
    if c0.is_positive() == c1.is_positive() {
        return Some(true);
    }
    let r = c0.neg_val().checked_div(c1).ok()?;
    if let Some(m) = vec_ratio(&rat_prime_vec(&r)?, k) {
        return Some(
            exact_affine_log_sign(&m.neg_val(), &Rat::one(), &b_rat, &t_val)? != Ordering::Equal,
        );
    }
    (*k == rat_prime_vec(&b_rat)?).then(|| QuadSurd::from_rat(&r) != t_val)
}

fn exact_affine_log_sign(c0: &Rat, c1: &Rat, base: &Rat, t: &QuadSurd) -> Option<Ordering> {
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

pub(crate) fn solve_u_with_log(
    slot: &ExpSlot,
    base: &Rat,
    t: &QuadSurd,
    delta: &Rat,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    let be = rat_expr(base);
    let log_t = if be == Expr::int(10) {
        Expr::log10(t.to_expr())
    } else {
        Expr::log(t.to_expr(), be)
    };
    let target = affine_expr(delta, &Rat::one(), log_t.clone());
    match slot {
        ExpSlot::Poly(p) if p.degree() == Some(1) => {
            let inv = p.coeff(1).checked_recip().ok()?;
            Some(vec![affine_expr(
                &p.coeff(0).neg_val().checked_mul(&inv).ok()?,
                &inv,
                target,
            )])
        }
        ExpSlot::Poly(p) if p.degree() == Some(2) => solve_u_log_quad(p, base, t, delta, log_t),
        ExpSlot::Rat(rf, _)
            if rf.numer.degree().unwrap_or(0) <= 1 && rf.denom.degree() == Some(1) =>
        {
            solve_u_log_rat(&rf.numer, &rf.denom, base, t, delta, target)
        }
        ExpSlot::Opaque(Expr::Func(FuncKind::Sqrt, args)) if args.len() == 1 => {
            if exact_affine_log_sign(delta, &Rat::one(), base, t)? == Ordering::Less {
                return Some(Vec::new());
            }
            let p = UniPoly::from_expr(&args[0], var).ok()??;
            let inv = (p.degree() == Some(1))
                .then(|| p.coeff(1).checked_recip().ok())
                .flatten()?;
            Some(vec![affine_expr(
                &p.coeff(0).neg_val().checked_mul(&inv).ok()?,
                &inv,
                Expr::pow(target, Expr::int(2)),
            )])
        }
        _ => None,
    }
}

fn solve_u_log_quad(
    p: &UniPoly,
    base: &Rat,
    t: &QuadSurd,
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
    match exact_affine_log_sign(&c0, &fa, base, t)? {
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

fn solve_u_log_rat(
    numer: &UniPoly,
    denom: &UniPoly,
    base: &Rat,
    t: &QuadSurd,
    delta: &Rat,
    target: Expr,
) -> Option<Vec<Expr>> {
    let (p, q, r, s) = (
        numer.coeff(1),
        numer.coeff(0),
        denom.coeff(1),
        denom.coeff(0),
    );
    if exact_affine_log_sign(
        &r.checked_mul(delta).ok()?.checked_sub(&p).ok()?,
        &r,
        base,
        t,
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

pub(crate) fn solve_u_exact_rat(
    slot: &ExpSlot,
    val: &Rat,
    var: &SymbolId,
    opts: &Opts,
) -> Option<Vec<Expr>> {
    let eq = Expr::rel(RelOp::Eq, slot.to_expr(var), rat_expr(val));
    let (inner, _) = super::super::api::solve_with_report(&eq, opts).ok()?;
    match inner.answer {
        Answer::RootSet { roots, .. } => Some(roots.into_iter().map(|r| r.expr).collect()),
        Answer::NoSolution { .. } => Some(Vec::new()),
        _ => None,
    }
}
