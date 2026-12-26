//! Rational-exponential evaluation, prime-vector unit scaling, and log-point
//! comparison helpers for `ineq_exp_v43_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::super::exp_subst_eval::{
    add_scaled_vec, eval_const_exp_rat, rat_expr, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::super::ineq_exp_subst_parse::{PrimeVec, norm_unit_gt_one};
use super::super::ineq_varbase_verify::poly_pow;
use super::{
    FactoredModel, MixedPt, RatFrac, ReqGuards, gcd_i64, int_exp, lcm_i64, parse_affine_pow, pv,
};
use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

pub(super) fn unit_base_scale(unit: &PrimeVec) -> Option<(Rat, i32)> {
    let mut lcm = 1i64;
    for r in unit.values() {
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 12 {
            return None;
        }
    }
    Some((
        vec_to_const_rat(&scale_vec(unit, &Rat::from_i64(lcm))?)?,
        i32::try_from(lcm).ok()?,
    ))
}

pub(super) fn common_unit(vecs: &[PrimeVec]) -> Option<PrimeVec> {
    let base = norm_unit_gt_one(vecs.iter().find(|v| !v.is_empty())?)?;
    let (mut rs, mut lcm, mut g) = (Vec::with_capacity(vecs.len()), 1i64, 0i64);
    for v in vecs.iter().filter(|v| !v.is_empty()) {
        let r = vec_ratio(v, &base)?;
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 12 {
            return None;
        }
        rs.push(r);
    }
    for r in rs {
        g = gcd_i64(
            g,
            r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?,
        );
    }
    (g > 0)
        .then(|| scale_vec(&base, &Rat::new(Int::from_i64(g), Int::from_i64(lcm)).ok()?))
        .flatten()
}

pub(super) fn surd_pv(s: &QuadSurd) -> Option<PrimeVec> {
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

pub(super) fn lift_log(t: &QuadSurd, unit: &PrimeVec) -> Option<(Expr, Option<(Rat, Rat)>)> {
    if let Some(k) = surd_pv(t).and_then(|pv| vec_ratio(&pv, unit)) {
        return Some((rat_expr(&k), None));
    }
    let (base, q) = unit_base_scale(unit)?;
    let log_e = |a: Expr, b: &Rat| {
        if *b == Rat::from_i64(10) {
            Expr::log10(a)
        } else {
            Expr::log(a, rat_expr(b))
        }
    };
    if t.b().is_zero() {
        let ea = t.a().checked_pow(q).ok()?;
        return Some((log_e(rat_expr(&ea), &base), Some((ea, base))));
    }
    if t.a().is_zero() && t.b().is_positive() {
        let sq = t
            .b()
            .checked_mul(t.b())
            .ok()?
            .checked_mul(&Rat::from_int(t.d().clone()))
            .ok()?;
        let (ea, eb) = (sq.checked_pow(q).ok()?, base.checked_pow(2).ok()?);
        return Some((log_e(rat_expr(&ea), &eb), Some((ea, eb))));
    }
    let le = log_e(t.to_expr(), &base);
    Some((
        if q == 1 {
            le
        } else {
            Expr::mul(vec![Expr::int(i64::from(q)), le])
        },
        None,
    ))
}

pub(super) fn cmp_log_rat(arg: &Rat, base: &Rat, q: &Rat) -> Option<Ordering> {
    let (p, d) = (
        i32::try_from(q.numer().to_i64()?).ok()?,
        i32::try_from(q.denom().to_i64()?).ok()?,
    );
    if p.abs() <= 32 && (1..=16).contains(&d) {
        Some(arg.checked_pow(d).ok()?.cmp(&base.checked_pow(p).ok()?))
    } else {
        None
    }
}

fn cmp_log_surd(arg: &Rat, base: &Rat, s: &QuadSurd) -> Option<Ordering> {
    if s.b().is_zero() {
        return cmp_log_rat(arg, base, s.a());
    }
    for n in -12i32..=12 {
        let (mut a, mut b) = (Rat::from_i64(i64::from(n)), Rat::from_i64(i64::from(n + 1)));
        if s.cmp_real(&QuadSurd::from_rat(&a)).ok()? != Ordering::Greater
            || s.cmp_real(&QuadSurd::from_rat(&b)).ok()? != Ordering::Less
        {
            continue;
        }
        for _ in 0..4 {
            if cmp_log_rat(arg, base, &a)? != Ordering::Greater {
                return Some(Ordering::Less);
            }
            if cmp_log_rat(arg, base, &b)? != Ordering::Less {
                return Some(Ordering::Greater);
            }
            let mid = a
                .checked_add(&b)
                .ok()?
                .checked_div(&Rat::from_i64(2))
                .ok()?;
            let (sm, lm) = (
                s.cmp_real(&QuadSurd::from_rat(&mid)).ok()?,
                cmp_log_rat(arg, base, &mid)?,
            );
            if lm != sm {
                return Some(lm);
            }
            if sm == Ordering::Less {
                b = mid;
            } else {
                a = mid;
            }
        }
        return None;
    }
    None
}

pub(super) fn cmp_pt(a: &MixedPt, b: &MixedPt) -> Option<Ordering> {
    match (&a.surd, &b.surd, &a.log_t, &b.log_t) {
        (Some(x), Some(y), _, _) => x.cmp_real(y).ok(),
        (_, _, Some((t1, _)), Some((t2, _))) => t1.cmp_real(t2).ok(),
        (_, Some(y), Some((_, Some((arg, base)))), _) => cmp_log_surd(arg, base, y),
        (Some(x), _, _, Some((_, Some((arg, base))))) => {
            cmp_log_surd(arg, base, x).map(Ordering::reverse)
        }
        _ => None,
    }
}

fn lcd_add(a: RatFrac, b: RatFrac, neg_b: bool) -> Option<RatFrac> {
    let g = a.1.checked_gcd(&b.1).ok()?;
    let (sa, sb) = (
        b.1.checked_div_rem(&g).ok()?.0,
        a.1.checked_div_rem(&g).ok()?.0,
    );
    let (l, r) = (a.0.checked_mul(&sa).ok()?, b.0.checked_mul(&sb).ok()?);
    Some((
        if neg_b {
            l.checked_sub(&r).ok()?
        } else {
            l.checked_add(&r).ok()?
        },
        a.1.checked_mul(&sa).ok()?,
    ))
}

pub(super) fn eval_rat_t(
    expr: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    delta: &Rat,
    poles: &mut Vec<UniPoly>,
    neq: &mut Vec<Expr>,
) -> Option<RatFrac> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return Some((UniPoly::constant(r), UniPoly::one()));
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_fold((UniPoly::zero(), UniPoly::one()), |a, x| {
                lcd_add(a, eval_rat_t(x, var, unit, delta, poles, neq)?, false)
            }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold((UniPoly::one(), UniPoly::one()), |a, x| {
                let f = eval_rat_t(x, var, unit, delta, poles, neq)?;
                Some((a.0.checked_mul(&f.0).ok()?, a.1.checked_mul(&f.1).ok()?))
            }),
        Expr::Pow(b, e) if b.free_symbols().is_empty() && e.free_symbols().contains(var) => {
            let (c, v) = parse_affine_pow(b, e, var, delta)?;
            let d = vec_ratio(&v, unit)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())?;
            let mag = usize::try_from(d.unsigned_abs()).ok().filter(|&k| k <= 6)?;
            let mut mono = vec![Rat::zero(); mag + 1];
            mono[mag] = Rat::one();
            let p = UniPoly::from_coeffs(mono).ok()?;
            Some(if d >= 0 {
                (p.checked_scale(&c).ok()?, UniPoly::one())
            } else {
                (UniPoly::constant(c), p)
            })
        }
        Expr::Pow(b, e) => {
            let k = int_exp(e).filter(|k| (1..=4).contains(&k.unsigned_abs()))?;
            let ((bn, bd), mag) = (
                eval_rat_t(b, var, unit, delta, poles, neq)?,
                k.unsigned_abs() as u32,
            );
            if k > 0 {
                return Some((poly_pow(&bn, mag)?, poly_pow(&bd, mag)?));
            }
            if bn.is_zero() {
                return None;
            }
            poles.push(bn.clone());
            if !neq.contains(b.as_ref()) {
                neq.push(b.as_ref().clone());
            }
            Some((poly_pow(&bd, mag)?, poly_pow(&bn, mag)?))
        }
        _ => None,
    }
}

fn collect_deltas(expr: &Expr, var: &SymbolId, out: &mut Vec<Rat>) {
    if out.len() >= 5 {
        return;
    }
    if let Expr::Pow(b, e) = expr
        && e.free_symbols().contains(var)
        && b.free_symbols().is_empty()
    {
        if let Ok(Some(ep)) = UniPoly::from_expr(e, var)
            && ep.degree() == Some(1)
            && !ep.coeff(0).is_integer()
            && let Ok(d) = ep.coeff(0).neg_val().checked_div(&ep.coeff(1))
            && !out.contains(&d)
        {
            out.push(d);
        }
        return;
    }
    let _ = expr.any_child(|c| {
        collect_deltas(c, var, out);
        false
    });
}

pub(super) fn extract_rat_exp(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<FactoredModel> {
    let mut deltas = vec![Rat::zero()];
    collect_deltas(left, var, &mut deltas);
    collect_deltas(right, var, &mut deltas);
    for delta in deltas {
        if let Some((unit, e_num, e_den, e_poles, neq)) =
            pv::extract_pv_rat(left, right, var, &delta)
        {
            return Some(FactoredModel {
                op,
                p_num: UniPoly::one(),
                p_den: UniPoly::one(),
                p_poles: Vec::new(),
                e_num,
                e_den,
                e_poles,
                unit,
                shift: delta,
                guards: ReqGuards {
                    neq,
                    nonneg: Vec::new(),
                },
            });
        }
    }
    None
}

pub(super) fn flatten_dist(expr: &Expr, scale: Rat, out: &mut Vec<(Rat, Expr)>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_dist(x, scale.clone(), out)),
        Expr::Mul(xs) => {
            let (mut r, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(c) = eval_const_exp_rat(x, 0)
                    && let Ok(n) = r.checked_mul(&c)
                {
                    r = n;
                    continue;
                }
                if matches!(x, Expr::Add(_)) && add.is_none() {
                    add = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(Expr::Add(items)) = add
                && items.len() <= 6
            {
                items.iter().for_each(|it| {
                    let mut p = rest.clone();
                    p.push(it.clone());
                    flatten_dist(
                        &if p.len() == 1 {
                            p.remove(0)
                        } else {
                            Expr::mul(p)
                        },
                        r.clone(),
                        out,
                    );
                });
                return;
            }
            out.push((scale, expr.clone()));
        }
        _ => out.push((scale, expr.clone())),
    }
}

pub(super) fn prime_terms_to_poly(
    terms: Vec<(PrimeVec, Rat)>,
    max_deg: usize,
) -> Option<(PrimeVec, UniPoly)> {
    let (v0, neg, mut diffs) = (
        terms.first()?.0.clone(),
        Rat::from_i64(-1),
        Vec::with_capacity(terms.len()),
    );
    for (mut w, c) in terms {
        add_scaled_vec(&mut w, &v0, &neg)?;
        diffs.push((w, c));
    }
    let unit = common_unit(&diffs.iter().map(|(w, _)| w.clone()).collect::<Vec<_>>())?;
    let (mut lo, mut hi, mut es) = (0i64, 0i64, Vec::with_capacity(diffs.len()));
    for (w, c) in diffs {
        let d = vec_ratio(&w, &unit)
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())?;
        (lo, hi) = (lo.min(d), hi.max(d));
        es.push((d, c));
    }
    let mut cs = vec![
        Rat::zero();
        usize::try_from(hi - lo)
            .ok()
            .filter(|&s| (1..=max_deg).contains(&s))?
            + 1
    ];
    for (d, c) in es {
        let i = usize::try_from(d - lo).ok()?;
        cs[i] = cs[i].checked_add(&c).ok()?;
    }
    Some((unit, UniPoly::from_coeffs(cs).ok()?))
}
