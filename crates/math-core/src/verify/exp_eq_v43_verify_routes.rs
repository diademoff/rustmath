//! Prime-vector rational, absolute-value, top-fraction, and monotone no-solution
//! verification routes for `exp_eq_v43_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::exp_subst_eval::{
    add_scaled_vec, const_base_primes, eval_const_exp_rat, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::super::{eval, exact_eval, interval_roots};
use super::{
    PrimeVec, PvFrac, PvPoly, PvState, Slot, align_exp, entries_to_unipoly, ext, lcm_i64, pv_fadd,
    pv_gt_one, pv_mul,
};

fn pv_one() -> PvPoly {
    BTreeMap::from([(BTreeMap::new(), Rat::one())])
}

fn parse_pv(expr: &Expr, st: &mut PvState<'_>) -> Option<PvFrac> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        let num = if r.is_zero() {
            BTreeMap::new()
        } else {
            BTreeMap::from([(BTreeMap::new(), r)])
        };
        return Some((num, pv_one()));
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold((BTreeMap::new(), pv_one()), |a, x| {
            pv_fadd(&a, &parse_pv(x, st)?, 1)
        }),
        Expr::Mul(xs) => xs.iter().try_fold((pv_one(), pv_one()), |a, x| {
            let (n, d) = parse_pv(x, st)?;
            Some((pv_mul(&a.0, &n)?, pv_mul(&a.1, &d)?))
        }),
        Expr::Pow(b, e) if e.free_symbols().contains(st.var) => parse_pv_var_pow(b, e, st),
        Expr::Pow(b, e) => parse_pv_const_pow(b, e, st),
        _ => None,
    }
}

fn parse_pv_var_pow(b: &Expr, e: &Expr, st: &mut PvState<'_>) -> Option<PvFrac> {
    let (base, exp) = match b {
        Expr::Pow(ib, ie) => (ib.as_ref(), Expr::mul(vec![ie.as_ref().clone(), e.clone()])),
        _ => (b, e.clone()),
    };
    let (bp, (sl, sh)) = (
        const_base_primes(base)?,
        align_exp(&exp, st.var, &mut st.slot)?,
    );
    let eff = sh.checked_add(&sl.checked_mul(st.delta).ok()?).ok()?;
    let c = if eff.is_zero() {
        Rat::one()
    } else {
        vec_to_const_rat(&scale_vec(&bp, &eff)?)?
    };
    Some((BTreeMap::from([(scale_vec(&bp, &sl)?, c)]), pv_one()))
}

fn parse_pv_const_pow(b: &Expr, e: &Expr, st: &mut PvState<'_>) -> Option<PvFrac> {
    let ei = eval_const_exp_rat(e, 0)
        .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
        .and_then(|n| i32::try_from(n).ok())?;
    let (n, d) = parse_pv(b, st)?;
    if !(-4..=4).contains(&ei) || (ei < 0 && n.is_empty()) {
        return None;
    }
    if ei < 0 {
        st.dens.push(n.clone());
    }
    let (bn, bd) = if ei < 0 { (&d, &n) } else { (&n, &d) };
    (0..ei.unsigned_abs()).try_fold((pv_one(), pv_one()), |a, _| {
        Some((pv_mul(&a.0, bn)?, pv_mul(&a.1, bd)?))
    })
}

fn pv_eval_rel(
    poly: &PvPoly,
    origin: &PrimeVec,
    unit: &PrimeVec,
    t: &QuadSurd,
) -> Option<QuadSurd> {
    let mut acc = eval::zero_surd();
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
            eval::one_surd().checked_div(&mag).ok()?
        } else {
            mag
        };
        acc = acc
            .checked_add(&QuadSurd::from_rat(c).checked_mul(&pw).ok()?)
            .ok()?;
    }
    Some(acc)
}

fn pv_nonzero_at(poly: &PvPoly, unit: &PrimeVec, t: &QuadSurd) -> Option<bool> {
    if poly.is_empty() {
        return Some(false);
    }
    if poly.values().all(Rat::is_positive) || poly.values().all(Rat::is_negative) {
        return Some(true);
    }
    if let Some(v) = pv_eval_rel(poly, poly.keys().next()?, unit, t) {
        return Some(v.sign_real().ok()? != Ordering::Equal);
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
    let t_lt_1 = t.cmp_real(&eval::one_surd()).ok()? == Ordering::Less;
    (pv_gt_one(base_k)? == t_lt_1
        && c0.checked_add(&rc).ok()?.sign_real().ok()? == s0
        && s0 != Ordering::Equal)
        .then_some(true)
}

fn collect_pv_unit(diff: &PvPoly) -> Option<(PrimeVec, Vec<(i64, Rat)>)> {
    let origin = diff.keys().next()?.clone();
    let diffs: Vec<PrimeVec> = diff
        .keys()
        .map(|k| {
            let mut d = k.clone();
            add_scaled_vec(&mut d, &origin, &Rat::from_i64(-1))?;
            Some(d)
        })
        .collect::<Option<_>>()?;
    let raw_u = diffs.iter().find(|d| !d.is_empty())?.clone();
    let (mut ratios, mut lcm) = (Vec::with_capacity(diff.len()), 1i64);
    for d in &diffs {
        let r = vec_ratio(d, &raw_u)?;
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 12 {
            return None;
        }
        ratios.push(r);
    }
    let mut unit = scale_vec(&raw_u, &Rat::new(Int::one(), Int::from_i64(lcm)).ok()?)?;
    let flip = !pv_gt_one(&unit)?;
    if flip {
        unit = scale_vec(&unit, &Rat::from_i64(-1))?;
    }
    let entries: Vec<(i64, Rat)> = diff
        .values()
        .zip(ratios)
        .map(|(c, r)| {
            let d = r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?;
            Some((if flip { -d } else { d }, c.clone()))
        })
        .collect::<Option<_>>()?;
    Some((unit, entries))
}

fn pv_roots(diff: &PvPoly, st: &PvState<'_>, nonneg_guard: Option<&PvPoly>) -> Option<Vec<Expr>> {
    let slot = st.slot.as_ref()?;
    let (unit, entries) = collect_pv_unit(diff)?;
    let mut out = Vec::new();
    for t in interval_roots::roots_of(&entries_to_unipoly(&entries)?)? {
        if t.sign_real().ok() != Some(Ordering::Greater) {
            continue;
        }
        if let Some(fb) = nonneg_guard
            && !fb.is_empty()
            && pv_eval_rel(fb, fb.keys().next()?, &unit, &t)?
                .sign_real()
                .ok()?
                == Ordering::Less
        {
            continue;
        }
        if !st
            .dens
            .iter()
            .try_fold(true, |ok, d| Some(ok && pv_nonzero_at(d, &unit, &t)?))?
        {
            continue;
        }
        out.extend(ext::solve_t(slot, &unit, &t, st.delta, st.var)?);
    }
    Some(out)
}

pub(super) fn derive_top_frac(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    delta: &Rat,
) -> Option<Vec<Expr>> {
    let Expr::Mul(items) = (match (left, right) {
        (f, Expr::Int(v)) | (Expr::Int(v), f) if v.is_zero() => f,
        _ => return None,
    }) else {
        return None;
    };
    let (mut nums, mut dens) = (Vec::new(), Vec::new());
    for it in items {
        if let Expr::Pow(b, e) = it
            && eval_const_exp_rat(e, 0).is_some_and(|r| r.is_negative())
        {
            dens.push(b.as_ref().clone());
        } else {
            nums.push(it.clone());
        }
    }
    if dens.is_empty() || nums.is_empty() {
        return None;
    }
    let num = if nums.len() == 1 {
        nums.remove(0)
    } else {
        Expr::mul(nums)
    };
    derive_abs_or_pv(&num, &Expr::int(0), var, delta)?
        .into_iter()
        .try_fold(Vec::new(), |mut acc, r| {
            if exact_eval::constant_expr_value(&r).is_some()
                || dens
                    .iter()
                    .try_fold(true, |ok, d| Some(ok && top_den_nonzero_log(d, var, &r)?))?
            {
                acc.push(r);
            }
            Some(acc)
        })
}

fn top_den_nonzero_log(den: &Expr, var: &SymbolId, root: &Expr) -> Option<bool> {
    let (br, tv) = match root {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => (
            eval_const_exp_rat(&a[1], 0)?,
            exact_eval::constant_expr_value(&a[0])?,
        ),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            (Rat::from_i64(10), exact_eval::constant_expr_value(&a[0])?)
        }
        _ => return None,
    };
    let zero = Rat::zero();
    let mut st = PvState {
        var,
        delta: &zero,
        slot: None,
        dens: Vec::new(),
    };
    let (dp, dd) = parse_pv(den, &mut st)?;
    if !dp.is_empty()
        && !dd.is_empty()
        && (dp.values().all(Rat::is_positive) || dp.values().all(Rat::is_negative))
    {
        return Some(true);
    }
    if !matches!(&st.slot, Some(Slot::Poly(p)) if p.degree() == Some(1) && p.coeff(1).is_one() && p.coeff(0).is_zero())
    {
        return None;
    }
    let (c0, (k, c1)) = (
        dp.get(&BTreeMap::new())?,
        (dp.len() == 2)
            .then(|| dp.iter().find(|(k, _)| !k.is_empty()))
            .flatten()?,
    );
    if c0.is_positive() == c1.is_positive() {
        return Some(true);
    }
    let r = c0.neg_val().checked_div(c1).ok()?;
    if let Some(m) = vec_ratio(&rat_prime_vec(&r)?, k) {
        return Some(ext::affine_log_sign(&m.neg_val(), &Rat::one(), &br, &tv)? != Ordering::Equal);
    }
    (*k == rat_prime_vec(&br)?).then(|| QuadSurd::from_rat(&r) != tv)
}

pub(super) fn derive_abs_or_pv(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    delta: &Rat,
) -> Option<Vec<Expr>> {
    let mut st = PvState {
        var,
        delta,
        slot: None,
        dens: Vec::new(),
    };
    if let Some((inner, other)) = match (left, right) {
        (Expr::Func(FuncKind::Abs, a), o) | (o, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => {
            Some((&a[0], o))
        }
        _ => None,
    } {
        let (fa, fb) = (parse_pv(inner, &mut st)?, parse_pv(other, &mut st)?);
        let mut out = Vec::new();
        for sign in [-1i64, 1] {
            let diff = pv_fadd(&fa, &fb, sign)?;
            if diff.0.is_empty() {
                return None;
            }
            if diff.0.len() > 1 {
                out.extend(pv_roots(&diff.0, &st, Some(&fb.0))?);
            }
        }
        return Some(out);
    }
    let diff = pv_fadd(&parse_pv(left, &mut st)?, &parse_pv(right, &mut st)?, -1)?;
    if diff.0.is_empty() {
        return None;
    }
    if diff.0.len() == 1 {
        return Some(Vec::new());
    }
    pv_roots(&diff.0, &st, None).or_else(|| monotone_pv_empty(&diff.0).then(Vec::new))
}

fn monotone_pv_empty(poly: &PvPoly) -> bool {
    let Some(ts): Option<Vec<(Rat, Rat)>> = (poly.len() == 3)
        .then(|| {
            poly.iter()
                .map(|(k, c)| Some((vec_to_const_rat(k)?, c.clone())))
                .collect()
        })
        .flatten()
    else {
        return false;
    };
    (0..3).any(|i| {
        let ((b0, c0), rest) = (
            &ts[i],
            ts.iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x)
                .collect::<Vec<_>>(),
        );
        let [(b1, c1), (b2, c2)] = rest.as_slice() else {
            return false;
        };
        let (Ok(k1), Ok(k2), Ok(r1), Ok(r2)) = (
            c1.neg_val().checked_div(c0),
            c2.neg_val().checked_div(c0),
            b1.checked_div(b0),
            b2.checked_div(b0),
        ) else {
            return false;
        };
        ((r1 >= Rat::one() && r2 <= Rat::one()) || (r1 <= Rat::one() && r2 >= Rat::one()))
            && (-6..=6i32).any(|d| {
                r1.checked_pow(d)
                    .ok()
                    .and_then(|p| k1.checked_mul(&p).ok())
                    .is_some_and(|v| v >= Rat::one())
                    && r2
                        .checked_pow(d)
                        .ok()
                        .and_then(|p| k2.checked_mul(&p).ok())
                        .is_some_and(|v| v >= Rat::one())
            })
    })
}
