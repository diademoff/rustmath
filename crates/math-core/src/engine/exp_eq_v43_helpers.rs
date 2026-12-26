//! Prime-vector rational parsing, exponent alignment, and log-target helpers for `exp_eq_v43`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::rational::{RationalForm, extract_rational};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    add_scaled_vec, const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::poly_extract::rat_expr;

#[path = "exp_eq_v43_helpers_eval.rs"]
mod eval;

pub(super) use eval::{
    collect_shift_deltas, eval_pv_sign_at, parse_pv_frac, pv_nonzero_at, solve_u_exact_rat,
    solve_u_with_log, top_den_nonzero_log,
};

pub(super) type PrimeVec = BTreeMap<i64, Rat>;
pub(super) type PvPoly = BTreeMap<PrimeVec, Rat>;
pub(super) type PvFrac = (PvPoly, PvPoly);

const MAX_PV_TERMS: usize = 32;
const MAX_POLY_DEG: usize = 6;

#[derive(Clone, Debug)]
pub(super) enum ExpSlot {
    Poly(UniPoly),
    Rat(RationalForm, Expr),
    Opaque(Expr),
}

impl ExpSlot {
    pub(super) fn to_expr(&self, var: &SymbolId) -> Expr {
        match self {
            Self::Poly(p) => p.to_expr(var),
            Self::Rat(_, e) | Self::Opaque(e) => e.clone(),
        }
    }
}

pub(super) struct PvCtx<'a> {
    pub(super) var: &'a SymbolId,
    pub(super) delta: &'a Rat,
    pub(super) shared: Option<ExpSlot>,
    pub(super) guards: Vec<Constraint>,
    pub(super) den_polys: Vec<PvPoly>,
}

pub(super) fn pv_const(r: Rat) -> PvPoly {
    if r.is_zero() {
        BTreeMap::new()
    } else {
        BTreeMap::from([(BTreeMap::new(), r)])
    }
}

pub(super) fn pv_add_poly(a: &PvPoly, b: &PvPoly, scale_b: &Rat) -> Option<PvPoly> {
    let mut out = a.clone();
    for (k, v) in b {
        let next = out
            .get(k)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(&v.checked_mul(scale_b).ok()?)
            .ok()?;
        if next.is_zero() {
            out.remove(k);
        } else {
            out.insert(k.clone(), next);
        }
    }
    (out.len() <= MAX_PV_TERMS).then_some(out)
}

pub(super) fn pv_mul_poly(a: &PvPoly, b: &PvPoly) -> Option<PvPoly> {
    let mut out: PvPoly = BTreeMap::new();
    for (ka, va) in a {
        for (kb, vb) in b {
            let mut key = ka.clone();
            add_scaled_vec(&mut key, kb, &Rat::one())?;
            let next = out
                .get(&key)
                .cloned()
                .unwrap_or_else(Rat::zero)
                .checked_add(&va.checked_mul(vb).ok()?)
                .ok()?;
            if next.is_zero() {
                out.remove(&key);
            } else {
                out.insert(key, next);
            }
            if out.len() > MAX_PV_TERMS {
                return None;
            }
        }
    }
    Some(out)
}

pub(super) fn pv_frac_add((n1, d1): &PvFrac, (n2, d2): &PvFrac, sign: i64) -> Option<PvFrac> {
    let s = Rat::from_i64(sign);
    if d1 == d2 {
        return Some((pv_add_poly(n1, n2, &s)?, d1.clone()));
    }
    Some((
        pv_add_poly(&pv_mul_poly(n1, d2)?, &pv_mul_poly(n2, d1)?, &s)?,
        pv_mul_poly(d1, d2)?,
    ))
}

pub(super) fn pv_frac_pow((n, d): &PvFrac, exp: i32) -> Option<PvFrac> {
    if !(-4..=4).contains(&exp) || (exp < 0 && n.is_empty()) {
        return None;
    }
    let (bn, bd) = if exp < 0 { (d, n) } else { (n, d) };
    (0..exp.unsigned_abs()).try_fold((pv_const(Rat::one()), pv_const(Rat::one())), |a, _| {
        Some((pv_mul_poly(&a.0, bn)?, pv_mul_poly(&a.1, bd)?))
    })
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

pub(super) fn flatten_add_signed(expr: &Expr, scale: Rat, out: &mut Vec<(Rat, Expr)>) {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .for_each(|x| flatten_add_signed(x, scale.clone(), out)),
        Expr::Mul(xs) => {
            let (mut r, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(c) = eval_const_rat(x) {
                    if let Ok(n) = r.checked_mul(&c) {
                        r = n;
                    } else {
                        out.push((scale, expr.clone()));
                        return;
                    }
                } else if matches!(x, Expr::Add(_)) && add.is_none() {
                    add = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(Expr::Add(items)) = add
                && items.len() <= 6
            {
                for it in items {
                    let mut p = rest.clone();
                    p.push(it.clone());
                    flatten_add_signed(
                        &if p.len() == 1 {
                            p.remove(0)
                        } else {
                            Expr::mul(p)
                        },
                        r.clone(),
                        out,
                    );
                }
                return;
            }
            out.push((scale, expr.clone()));
        }
        _ => out.push((scale, expr.clone())),
    }
}

pub(super) fn base_primes(expr: &Expr) -> Option<PrimeVec> {
    if let Some(pv) = const_base_primes(expr) {
        return Some(pv);
    }
    match expr {
        Expr::Mul(xs) => xs.iter().try_fold(BTreeMap::new(), |mut a, x| {
            add_scaled_vec(&mut a, &base_primes(x)?, &Rat::one())?;
            Some(a)
        }),
        Expr::Pow(b, e) => scale_vec(&base_primes(b)?, &eval_const_rat(e)?),
        _ => None,
    }
}

pub(super) fn surd_prime_vec(s: &QuadSurd) -> Option<PrimeVec> {
    if s.sign_real().ok()? != Ordering::Greater {
        return None;
    }
    if s.b().is_zero() {
        return rat_prime_vec(s.a());
    }
    if !s.a().is_zero() || !s.b().is_positive() {
        return None;
    }
    let mut pv = rat_prime_vec(s.b())?;
    add_scaled_vec(
        &mut pv,
        &rat_prime_vec(&Rat::from_int(s.d().clone()))?,
        &Rat::new(Int::one(), Int::from_i64(2)).ok()?,
    )?;
    Some(pv)
}

pub(super) fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x > 0).then(|| (a / x).checked_mul(b)).flatten()
}

pub(super) fn prime_vec_gt_one(vec: &PrimeVec) -> Option<bool> {
    if vec.is_empty() {
        return Some(false);
    }
    let mut lcm = 1i64;
    for r in vec.values() {
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 24 {
            return None;
        }
    }
    Some(vec_to_const_rat(&scale_vec(vec, &Rat::from_i64(lcm))?)? > Rat::one())
}

pub(super) fn affine_expr(c0: &Rat, c1: &Rat, e: Expr) -> Expr {
    let scaled = if c1.is_one() {
        e
    } else {
        Expr::mul(vec![rat_expr(c1), e])
    };
    if c0.is_zero() {
        scaled
    } else {
        Expr::add(vec![rat_expr(c0), scaled])
    }
}

pub(super) fn entries_to_unipoly(entries: &[(i64, Rat)]) -> Option<UniPoly> {
    let (lo, hi) = entries
        .iter()
        .fold((0i64, 0i64), |(a, b), (d, _)| (a.min(*d), b.max(*d)));
    let span = usize::try_from(hi - lo)
        .ok()
        .filter(|&s| (1..=MAX_POLY_DEG).contains(&s))?;
    let mut cs = vec![Rat::zero(); span + 1];
    for (d, c) in entries {
        let idx = usize::try_from(*d - lo).ok()?;
        cs[idx] = cs[idx].checked_add(c).ok()?;
    }
    UniPoly::from_coeffs(cs).ok()
}

fn simplify_sqrt_quot(expr: &Expr, var: &SymbolId) -> Option<(Expr, Constraint)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut den, mut nums) = (None, Vec::new());
    for item in items {
        if let Expr::Pow(b, e) = item
            && eval_const_rat(e) == Some(Rat::from_i64(-1))
            && den.is_none()
        {
            den = Some(b.as_ref().clone());
        } else {
            nums.push(item.clone());
        }
    }
    let den = den?;
    let sym = SymbolId::new("#s");
    let num_e = if nums.len() == 1 {
        nums.remove(0)
    } else {
        Expr::mul(nums)
    };
    let (np, dp) = (
        UniPoly::from_expr(&subst_sqrt_var(&num_e, var, &sym), &sym).ok()??,
        UniPoly::from_expr(&subst_sqrt_var(&den, var, &sym), &sym).ok()??,
    );
    if dp.degree() != Some(1) {
        return None;
    }
    let (q, r) = np.checked_div_rem(&dp).ok()?;
    (r.is_zero() && q.degree() == Some(1)).then(|| {
        (
            affine_expr(
                &q.coeff(0),
                &q.coeff(1),
                Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(var.clone())]),
            ),
            Constraint::non_zero(den),
        )
    })
}

fn subst_sqrt_var(e: &Expr, var: &SymbolId, sym: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if matches!(a.as_slice(), [Expr::Symbol(s)] if s == var) => {
            Expr::Symbol(sym.clone())
        }
        Expr::Symbol(s) if s == var => Expr::pow(Expr::Symbol(sym.clone()), Expr::int(2)),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| subst_sqrt_var(x, var, sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| subst_sqrt_var(x, var, sym)).collect()),
        Expr::Pow(b, p) => Expr::pow(subst_sqrt_var(b, var, sym), p.as_ref().clone()),
        _ => e.clone(),
    }
}

pub(super) fn align_exponent(
    raw_exp: &Expr,
    var: &SymbolId,
    shared: &mut Option<ExpSlot>,
    guards: &mut Vec<Constraint>,
) -> Option<(Rat, Rat)> {
    let exp = match simplify_sqrt_quot(raw_exp, var) {
        Some((sim, g)) => {
            if !guards.contains(&g) {
                guards.push(g);
            }
            sim
        }
        None => raw_exp.clone(),
    };
    if let Some(r) = eval_const_rat(&exp) {
        return Some((Rat::zero(), r));
    }
    if let Ok(Some(poly)) = UniPoly::from_expr(&exp, var)
        && let Some(deg) = poly.degree().filter(|&d| d >= 1)
    {
        let (shift, lead) = (poly.coeff(0), poly.leading_coeff()?.clone());
        let mut cs = vec![Rat::zero(); deg + 1];
        for (i, slot) in cs.iter_mut().enumerate().skip(1) {
            *slot = poly.coeff(i).checked_div(&lead).ok()?;
        }
        let norm = UniPoly::from_coeffs(cs).ok()?;
        return match shared {
            Some(ExpSlot::Poly(prev)) if *prev == norm => Some((lead, shift)),
            None => {
                *shared = Some(ExpSlot::Poly(norm));
                Some((lead, shift))
            }
            _ => None,
        };
    }
    if let Ok(Some(rf)) = extract_rational(&exp, var)
        && rf.denom.degree().is_some_and(|d| d >= 1)
    {
        return align_rational_exp(rf, &exp, shared);
    }
    eval::align_opaque_exp(&exp, var, shared)
}

fn align_rational_exp(
    rf: RationalForm,
    raw: &Expr,
    shared: &mut Option<ExpSlot>,
) -> Option<(Rat, Rat)> {
    let Some(ExpSlot::Rat(prev, _)) = shared else {
        if shared.is_some() {
            return None;
        }
        *shared = Some(ExpSlot::Rat(rf, raw.clone()));
        return Some((Rat::one(), Rat::zero()));
    };
    if prev.denom != rf.denom {
        return None;
    }
    let ((q0, r0), (q1, r1)) = (
        prev.numer.checked_div_rem(&prev.denom).ok()?,
        rf.numer.checked_div_rem(&rf.denom).ok()?,
    );
    let slope = (r0.degree()? == r1.degree()?)
        .then(|| r1.leading_coeff()?.checked_div(r0.leading_coeff()?).ok())
        .flatten()?;
    if r0.checked_scale(&slope).ok()? != r1 {
        return None;
    }
    let dq = q1.checked_sub(&q0.checked_scale(&slope).ok()?).ok()?;
    dq.degree()
        .is_none_or(|d| d == 0)
        .then(|| (slope, dq.coeff(0)))
}

pub(super) fn pv_poly_to_unipoly(poly: &PvPoly) -> Option<(UniPoly, PrimeVec)> {
    let origin = poly.keys().next()?.clone();
    let diffs: Vec<PrimeVec> = poly
        .keys()
        .map(|k| {
            let mut d = k.clone();
            add_scaled_vec(&mut d, &origin, &Rat::from_i64(-1))?;
            Some(d)
        })
        .collect::<Option<_>>()?;
    let raw_u = diffs.iter().find(|d| !d.is_empty())?.clone();
    let (mut ratios, mut lcm) = (Vec::with_capacity(poly.len()), 1i64);
    for d in &diffs {
        let r = vec_ratio(d, &raw_u)?;
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 12 {
            return None;
        }
        ratios.push(r);
    }
    let mut unit = scale_vec(&raw_u, &Rat::new(Int::one(), Int::from_i64(lcm)).ok()?)?;
    let flip = !prime_vec_gt_one(&unit)?;
    if flip {
        unit = scale_vec(&unit, &Rat::from_i64(-1))?;
    }
    let entries: Vec<(i64, Rat)> = poly
        .values()
        .zip(ratios)
        .map(|(c, r)| {
            let d = r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?;
            Some((if flip { -d } else { d }, c.clone()))
        })
        .collect::<Option<_>>()?;
    Some((entries_to_unipoly(&entries)?, unit))
}
