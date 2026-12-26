//! Independent TCB periodic family enumeration, inverse special angles, and
//! root-set optimization verification for `opt_v43_verify`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Completeness, Expr, FuncKind, PeriodicFamily, RelOp, Root, SubProof, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::{rat_interval, trig_v43_interval_verify};
use super::parse::{OptKind, parse_root_set_opt};

/// Exact special angle `r` (in multiples of `pi`) solving `sin(r*pi) = u` or `cos(r*pi) = u`.
pub(super) fn special_inv_pi(kind: FuncKind, u: &QuadSurd) -> Option<Rat> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let third = Rat::new(Int::one(), Int::from_i64(3)).ok()?;
    let quarter = Rat::new(Int::one(), Int::from_i64(4)).ok()?;
    let sixth = Rat::new(Int::one(), Int::from_i64(6)).ok()?;
    let s2 = QuadSurd::from_sqrt_rat(&Rat::from_i64(2)).ok()?;
    let s3 = QuadSurd::from_sqrt_rat(&Rat::from_i64(3)).ok()?;
    let half_s = QuadSurd::from_rat(&half);
    let h_s2 = half_s.checked_mul(&s2).ok()?;
    let h_s3 = half_s.checked_mul(&s3).ok()?;
    let neg = |v: &QuadSurd| QuadSurd::from_rat(&Rat::zero()).checked_sub(v).ok();
    let sin_angle = if u.is_zero() {
        Some(Rat::zero())
    } else if *u == QuadSurd::from_rat(&Rat::one()) {
        Some(half.clone())
    } else if Some(u.clone()) == neg(&QuadSurd::from_rat(&Rat::one())) {
        Some(half.neg_val())
    } else if *u == half_s {
        Some(sixth)
    } else if Some(u.clone()) == neg(&half_s) {
        Some(sixth.neg_val())
    } else if *u == h_s2 {
        Some(quarter)
    } else if Some(u.clone()) == neg(&h_s2) {
        Some(quarter.neg_val())
    } else if *u == h_s3 {
        Some(third)
    } else if Some(u.clone()) == neg(&h_s3) {
        Some(third.neg_val())
    } else {
        None
    }?;
    if kind == FuncKind::Sin {
        Some(sin_angle)
    } else {
        half.checked_sub(&sin_angle).ok()
    }
}

/// Enumerates ALL `base + k * per` inside `[lo, hi]` with certified boundary checks.
pub(super) fn enum_family_in_closed(
    base: &Expr,
    per: &Expr,
    lo: &Expr,
    hi: &Expr,
) -> Option<Vec<Expr>> {
    let (a_lo, _) = rat_interval::rat_interval(lo, 0)?;
    let (_, b_hi) = rat_interval::rat_interval(hi, 0)?;
    let (base_lo, base_hi) = rat_interval::rat_interval(base, 0)?;
    let (p_lo, p_hi) = rat_interval::rat_interval(per, 0)?;
    if !p_lo.is_positive() {
        return None;
    }
    let dl = a_lo.checked_sub(&base_hi).ok()?;
    let dh = b_hi.checked_sub(&base_lo).ok()?;
    let q_lo = dl
        .checked_div(if dl.is_negative() { &p_lo } else { &p_hi })
        .ok()?;
    let q_hi = dh
        .checked_div(if dh.is_negative() { &p_hi } else { &p_lo })
        .ok()?;
    let mut k0 = floor_rat(&q_lo)?.checked_sub(2)?;
    let k1 = floor_rat(&q_hi)?.checked_add(2)?;
    if k1.checked_sub(k0)? > 128 {
        return None;
    }
    let ge_lo = |k| {
        let p = trig_v43_interval_verify::shift_raw(base, per, k);
        trig_v43_interval_verify::cmp_const_real(&p, lo).map(|o| o != Ordering::Less)
    };
    let le_hi = |k| {
        let p = trig_v43_interval_verify::shift_raw(base, per, k);
        trig_v43_interval_verify::cmp_const_real(&p, hi).map(|o| o != Ordering::Greater)
    };
    if ge_lo(k0)? || le_hi(k1)? {
        return None;
    }
    let mut out = Vec::new();
    while k0 <= k1 {
        if ge_lo(k0)? && le_hi(k0)? {
            out.push(trig_v43_interval_verify::shift_raw(base, per, k0));
        }
        k0 += 1;
    }
    Some(out)
}

/// Verifies root-set extrema (`opt_min(set_builder(x in R, eq))` and `opt_argmin(eq, |x - c|)`).
pub(super) fn verify_root_set_opt(problem: &Expr, sub: &SubProof, claimed: &Expr) -> bool {
    let Some((kind, var, eq, center, filters)) = parse_root_set_opt(problem) else {
        return false;
    };
    if sub.problem != eq {
        return false;
    }
    let filter_refs: Vec<&Expr> = filters.iter().collect();
    match (&sub.answer, center) {
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            None,
        ) => verify_finite_root_extremum(kind, &var, roots, &filter_refs, claimed),
        (
            Answer::PeriodicSet {
                var: pv,
                families,
                completeness: Completeness::Complete,
            },
            None,
        ) if pv == &var => {
            verify_periodic_smallest_pos(kind, &var, families, &filter_refs, claimed)
        }
        (
            Answer::PeriodicSet {
                var: pv,
                families,
                completeness: Completeness::Complete,
            },
            Some(c),
        ) if pv == &var && kind == OptKind::ArgMin && filters.is_empty() => {
            verify_periodic_closest(families, &c, claimed)
        }
        _ => false,
    }
}

fn verify_finite_root_extremum(
    kind: OptKind,
    var: &SymbolId,
    roots: &[Root],
    filters: &[&Expr],
    claimed: &Expr,
) -> bool {
    let mut best: Option<&Expr> = None;
    for r in roots {
        if trig_v43_interval_verify::all_rels_hold(filters, var, &r.expr) != Some(true) {
            continue;
        }
        best = Some(match best {
            None => &r.expr,
            Some(prev) => {
                let Some(ord) = trig_v43_interval_verify::cmp_const_real(&r.expr, prev) else {
                    return false;
                };
                if (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater)
                {
                    &r.expr
                } else {
                    prev
                }
            }
        });
    }
    best.is_some_and(|b| trig_v43_interval_verify::const_eq(b, claimed))
}

fn verify_periodic_smallest_pos(
    kind: OptKind,
    var: &SymbolId,
    families: &[PeriodicFamily],
    filters: &[&Expr],
    claimed: &Expr,
) -> bool {
    if !kind.is_min() || filters.len() != 1 {
        return false;
    }
    let Expr::Rel(RelOp::Gt, l, r) = filters[0] else {
        return false;
    };
    if **l != Expr::Symbol(var.clone()) || **r != Expr::int(0) {
        return false;
    }
    let mut best: Option<Expr> = None;
    for f in families {
        let Some(cand) = smallest_positive_in_family(&f.base, &f.period) else {
            return false;
        };
        best = Some(match best {
            None => cand,
            Some(prev) => {
                let Some(ord) = trig_v43_interval_verify::cmp_const_real(&cand, &prev) else {
                    return false;
                };
                if ord == Ordering::Less { cand } else { prev }
            }
        });
    }
    best.is_some_and(|b| trig_v43_interval_verify::const_eq(&b, claimed))
}

fn smallest_positive_in_family(base: &Expr, per: &Expr) -> Option<Expr> {
    let (b_lo, _) = rat_interval::rat_interval(base, 0)?;
    let (p_lo, p_hi) = rat_interval::rat_interval(per, 0)?;
    if !p_lo.is_positive() {
        return None;
    }
    let neg_b = b_lo.neg_val();
    let q = neg_b
        .checked_div(if neg_b.is_negative() { &p_lo } else { &p_hi })
        .ok()?;
    let k = floor_rat(&q)?.checked_sub(2)?;
    let pos = |m| {
        let pt = trig_v43_interval_verify::shift_raw(base, per, m);
        trig_v43_interval_verify::cmp_const_real(&pt, &Expr::int(0)).map(|o| o == Ordering::Greater)
    };
    if pos(k)? {
        return None;
    }
    for step in 0..16 {
        let cur = k + step;
        if pos(cur + 1)? {
            return Some(trig_v43_interval_verify::shift_raw(base, per, cur + 1));
        }
    }
    None
}

fn verify_periodic_closest(families: &[PeriodicFamily], center: &Expr, claimed: &Expr) -> bool {
    let mut best: Option<(Expr, Expr)> = None;
    for f in families {
        let Some((pt, dist)) = closest_in_family(&f.base, &f.period, center) else {
            return false;
        };
        best = Some(match best {
            None => (pt, dist),
            Some((bp, bd)) => {
                let Some(ord) = trig_v43_interval_verify::cmp_const_real(&dist, &bd) else {
                    return false;
                };
                match ord {
                    Ordering::Less => (pt, dist),
                    Ordering::Greater => (bp, bd),
                    Ordering::Equal if trig_v43_interval_verify::const_eq(&pt, &bp) => (bp, bd),
                    Ordering::Equal => return false,
                }
            }
        });
    }
    best.is_some_and(|(bp, _)| trig_v43_interval_verify::const_eq(&bp, claimed))
}

fn closest_in_family(base: &Expr, per: &Expr, center: &Expr) -> Option<(Expr, Expr)> {
    let (b_lo, b_hi) = rat_interval::rat_interval(base, 0)?;
    let (c_lo, c_hi) = rat_interval::rat_interval(center, 0)?;
    let (p_lo, p_hi) = rat_interval::rat_interval(per, 0)?;
    if !p_lo.is_positive() {
        return None;
    }
    let dl = c_lo.checked_sub(&b_hi).ok()?;
    let dh = c_hi.checked_sub(&b_lo).ok()?;
    let q_lo = dl
        .checked_div(if dl.is_negative() { &p_lo } else { &p_hi })
        .ok()?;
    let q_hi = dh
        .checked_div(if dh.is_negative() { &p_hi } else { &p_lo })
        .ok()?;
    let k_lo = floor_rat(&q_lo)?.checked_sub(2)?;
    let k_hi = floor_rat(&q_hi)?.checked_add(2)?;
    if k_hi.checked_sub(k_lo)? > 16 {
        return None;
    }
    let pt_at = |k| trig_v43_interval_verify::shift_raw(base, per, k);
    if trig_v43_interval_verify::cmp_const_real(&pt_at(k_lo), center) != Some(Ordering::Less)
        || trig_v43_interval_verify::cmp_const_real(&pt_at(k_hi), center) != Some(Ordering::Greater)
    {
        return None;
    }
    let mut best: Option<(Expr, Expr)> = None;
    for k in k_lo..=k_hi {
        let pt = pt_at(k);
        let d = Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![
                pt.clone(),
                Expr::mul(vec![Expr::int(-1), center.clone()]),
            ])],
        );
        best = Some(match best {
            None => (pt, d),
            Some((bp, bd)) => match trig_v43_interval_verify::cmp_const_real(&d, &bd)? {
                Ordering::Less => (pt, d),
                Ordering::Greater => (bp, bd),
                Ordering::Equal => return None,
            },
        });
    }
    best
}

fn floor_rat(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}
