//! Polynomial collapse, pole checks, and periodic family comparison helpers for
//! `verify::trig_sc_poly`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, Completeness, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::{Int, Rat};
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

use super::trig_hom_proj::Poles;
use super::trig_sc_poly::TargetVar;

pub(super) fn check_families(
    ans: &Answer,
    x: &SymbolId,
    freq: &Rat,
    has_s: bool,
    has_c: bool,
    target: TargetVar,
    roots: &[Q],
) -> Option<bool> {
    let Answer::PeriodicSet {
        var,
        families,
        completeness: Completeness::Complete,
    } = ans
    else {
        return Some(false);
    };
    if var != x || families.is_empty() {
        return Some(false);
    }
    let expected = expected_family_pairs(freq, has_s, has_c, target, roots)?;
    let span = 2.0 * core::f64::consts::PI / rat_to_f64(freq)?;
    let mut actual_pairs = Vec::new();
    for fam in families {
        actual_pairs.push((
            super::numeric_eval::numeric_value(&fam.base)?,
            super::numeric_eval::numeric_value(&fam.period)?,
        ));
    }
    let exp_pts = expand_mod_span(&expected, span)?;
    let act_pts = expand_mod_span(&actual_pairs, span)?;
    Some(
        exp_pts.len() == act_pts.len()
            && exp_pts
                .iter()
                .all(|&e| act_pts.iter().any(|&a| (a - e).abs() < 1e-6)),
    )
}

fn expected_family_pairs(
    freq: &Rat,
    has_s: bool,
    has_c: bool,
    target: TargetVar,
    roots: &[Q],
) -> Option<Vec<(f64, f64)>> {
    let mut expected: Vec<(f64, f64)> = Vec::new();
    let f = rat_to_f64(freq)?;
    let pi = core::f64::consts::PI;
    if has_s {
        expected.push((0.0, pi / f));
    }
    if has_c {
        expected.push((pi / (2.0 * f), pi / f));
    }
    let use_f = if target == TargetVar::CosDouble {
        2.0 * f
    } else {
        f
    };
    for r in roots {
        let rv = surd_to_f64(r)?;
        match target {
            TargetVar::Cos | TargetVar::CosDouble => {
                let a = rv.clamp(-1.0, 1.0).acos();
                if (rv - 1.0).abs() < 1e-12 {
                    expected.push((0.0, 2.0 * pi / use_f));
                } else if (rv + 1.0).abs() < 1e-12 {
                    expected.push((pi / use_f, 2.0 * pi / use_f));
                } else if rv.abs() < 1e-12 {
                    expected.push((pi / (2.0 * use_f), pi / use_f));
                } else {
                    expected.push((a / use_f, 2.0 * pi / use_f));
                    expected.push(((2.0 * pi - a) / use_f, 2.0 * pi / use_f));
                }
            }
            TargetVar::Sin => {
                let a = rv.clamp(-1.0, 1.0).asin();
                if rv.abs() < 1e-12 {
                    expected.push((0.0, pi / use_f));
                } else if (rv - 1.0).abs() < 1e-12 {
                    expected.push((pi / (2.0 * use_f), 2.0 * pi / use_f));
                } else if (rv + 1.0).abs() < 1e-12 {
                    expected.push((3.0 * pi / (2.0 * use_f), 2.0 * pi / use_f));
                } else {
                    expected.push((a.rem_euclid(2.0 * pi) / use_f, 2.0 * pi / use_f));
                    expected.push(((pi - a).rem_euclid(2.0 * pi) / use_f, 2.0 * pi / use_f));
                }
            }
        }
    }
    Some(expected)
}

fn expand_mod_span(pairs: &[(f64, f64)], span: f64) -> Option<Vec<f64>> {
    let mut pts = Vec::new();
    for &(b, p) in pairs {
        if !b.is_finite() || !p.is_finite() || p <= 1e-9 {
            return None;
        }
        let count = (span / p).round();
        if (span / p - count).abs() > 1e-6 || !(1.0..=16.0).contains(&count) {
            return None;
        }
        for k in 0..(count as usize) {
            let v = (b + p * (k as f64)).rem_euclid(span);
            let v = if (v - span).abs() < 1e-8 { 0.0 } else { v };
            if !pts.iter().any(|&q: &f64| (q - v).abs() < 1e-6) {
                pts.push(v);
            }
        }
    }
    Some(pts)
}

fn rat_to_f64(r: &Rat) -> Option<f64> {
    Some(r.numer().to_i64()? as f64 / r.denom().to_i64()? as f64)
}

fn surd_to_f64(s: &Q) -> Option<f64> {
    let a = rat_to_f64(s.a())?;
    let b = rat_to_f64(s.b())?;
    let d = s.d().to_i64()? as f64;
    Some(a + b * d.sqrt())
}

pub(super) fn strip_sc_factors(p: &MultiPoly) -> Option<(MultiPoly, bool, bool)> {
    let (s, c) = (SymbolId::new("s"), SymbolId::new("c"));
    let ks = p.terms().keys().map(|m| *m.get(&s).unwrap_or(&0)).min()?;
    let kc = p.terms().keys().map(|m| *m.get(&c).unwrap_or(&0)).min()?;
    let mut terms = BTreeMap::new();
    for (mon, coeff) in p.terms() {
        let mut m = mon.clone();
        if ks > 0 {
            let d = m.get(&s).copied().unwrap_or(0) - ks;
            if d == 0 {
                m.remove(&s);
            } else {
                m.insert(s.clone(), d);
            }
        }
        if kc > 0 {
            let d = m.get(&c).copied().unwrap_or(0) - kc;
            if d == 0 {
                m.remove(&c);
            } else {
                m.insert(c.clone(), d);
            }
        }
        terms.insert(m, coeff.clone());
    }
    Some((MultiPoly::from_terms(terms).ok()?, ks > 0, kc > 0))
}

pub(super) fn den_vanishes_at_sc(den: &MultiPoly, sin_zero: bool) -> bool {
    let (sv, cv) = if sin_zero {
        (Rat::zero(), Rat::one())
    } else {
        (Rat::one(), Rat::zero())
    };
    let check = |s_val: Rat, c_val: Rat| {
        let mut acc = Rat::zero();
        for (mon, coeff) in den.terms() {
            let ds = *mon.get(&SymbolId::new("s")).unwrap_or(&0);
            let dc = *mon.get(&SymbolId::new("c")).unwrap_or(&0);
            let Ok(ps) = s_val.checked_pow(i32::try_from(ds).unwrap_or(0)) else {
                return true;
            };
            let Ok(pc) = c_val.checked_pow(i32::try_from(dc).unwrap_or(0)) else {
                return true;
            };
            let Ok(t) = coeff.checked_mul(&ps).and_then(|v| v.checked_mul(&pc)) else {
                return true;
            };
            let Ok(next) = acc.checked_add(&t) else {
                return true;
            };
            acc = next;
        }
        acc.is_zero()
    };
    check(sv.clone(), cv.clone()) || check(sv.neg_val(), cv.neg_val())
}

pub(super) fn collapse_even_var(p: &MultiPoly, elim: &str, keep: &str) -> Option<UniPoly> {
    let (e_sym, k_sym) = (SymbolId::new(elim), SymbolId::new(keep));
    let one_m_k2 = UniPoly::from_coeffs(vec![Rat::one(), Rat::zero(), Rat::from_i64(-1)]).ok()?;
    let mut acc = UniPoly::zero();
    for (mon, coeff) in p.terms() {
        let de = *mon.get(&e_sym).unwrap_or(&0);
        let dk = *mon.get(&k_sym).unwrap_or(&0) as usize;
        if de % 2 != 0 || dk + de as usize > 12 {
            return None;
        }
        let mut term = vec![Rat::zero(); dk + 1];
        term[dk] = coeff.clone();
        let mut poly = UniPoly::from_coeffs(term).ok()?;
        for _ in 0..(de / 2) {
            poly = poly.checked_mul(&one_m_k2).ok()?;
        }
        acc = acc.checked_add(&poly).ok()?;
    }
    Some(acc)
}

pub(super) fn even_poly_to_cos_double(q: &UniPoly, from_cos: bool) -> Option<UniPoly> {
    let deg = q.degree()?;
    if deg < 2 || !deg.is_multiple_of(2) {
        return None;
    }
    for k in (1..=deg).step_by(2) {
        if !q.coeff(k).is_zero() {
            return None;
        }
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let linear = UniPoly::from_coeffs(vec![
        half.clone(),
        if from_cos { half } else { half.neg_val() },
    ])
    .ok()?;
    let mut acc = UniPoly::zero();
    let mut pow = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    for k in (0..=deg).step_by(2) {
        let c = q.coeff(k);
        if !c.is_zero() {
            acc = acc.checked_add(&pow.checked_scale(&c).ok()?).ok()?;
        }
        if k + 2 <= deg {
            pow = pow.checked_mul(&linear).ok()?;
        }
    }
    Some(acc)
}

pub(super) fn is_root_pole(
    r: &Q,
    target: TargetVar,
    den: &MultiPoly,
    poles: &Poles,
) -> Option<bool> {
    let (zero, one, neg_one) = (
        Q::from_rat(&Rat::zero()),
        Q::from_rat(&Rat::one()),
        Q::from_rat(&Rat::from_i64(-1)),
    );
    let s_hit = match target {
        TargetVar::Sin => *r == zero,
        TargetVar::Cos => *r == one || *r == neg_one,
        TargetVar::CosDouble => *r == one,
    };
    let c_hit = match target {
        TargetVar::Cos => *r == zero,
        TargetVar::Sin => *r == one || *r == neg_one,
        TargetVar::CosDouble => *r == neg_one,
    };
    if (poles.sin && s_hit)
        || (poles.cos && c_hit)
        || (poles.pm1 && target == TargetVar::CosDouble && *r == zero)
    {
        return Some(true);
    }
    if den.as_constant().is_some() {
        return Some(false);
    }
    let (elim, keep) = match target {
        TargetVar::Sin => ("c", "s"),
        TargetVar::Cos | TargetVar::CosDouble => ("s", "c"),
    };
    let e_sym = SymbolId::new(elim);
    let mut flipped_terms = BTreeMap::new();
    for (mon, coeff) in den.terms() {
        let de = *mon.get(&e_sym).unwrap_or(&0);
        flipped_terms.insert(
            mon.clone(),
            if de % 2 == 1 {
                coeff.neg_val()
            } else {
                coeff.clone()
            },
        );
    }
    let sym_den = den
        .checked_mul(&MultiPoly::from_terms(flipped_terms).ok()?)
        .ok()?;
    let poly_k = collapse_even_var(&sym_den, elim, keep)?;
    let poly_t = if target == TargetVar::CosDouble {
        even_poly_to_cos_double(&poly_k, true)?
    } else {
        poly_k
    };
    if !poly_t.eval_surd(r).ok()?.is_zero() {
        return Some(false);
    }
    collapse_even_var(den, elim, keep).is_some().then_some(true)
}
