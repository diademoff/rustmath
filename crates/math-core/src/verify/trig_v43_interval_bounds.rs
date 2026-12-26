//! Certified bound extraction, exact `k`-window enumeration, periodic family
//! splitting, and interval-grid equivalence for `trig_v43_interval_verify`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, FuncKind, Interval, PeriodicFamily, RelOp, SymbolId};
use crate::num::Rat;

use super::super::trig_eq_verify_poles;
use super::eval_helpers::{
    cmp_const_real, cmp_ge, congruent_mod, const_rat_interval, pi_mul, pi_only, rat_lcm, shift_raw,
};

const MAX_K_WINDOW: i64 = 256;
const MAX_SPLIT_MULT: i64 = 48;

pub(crate) type BoundVal = (Expr, bool);
pub(crate) type Bounds = (Option<BoundVal>, Option<BoundVal>);
pub(crate) type RawIv = (Expr, bool, Expr, bool);

/// Extracts a 1-variable bound (`a*x + b*pi op c` or `|a*x + b*pi| <=/< c`).
pub(crate) fn extract_bound(rel: &Expr, var: &SymbolId, bounds: &mut Bounds) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return false;
    }
    let (lhs, c, eff) = match (l.free_symbols().is_empty(), r.free_symbols().is_empty()) {
        (false, true) => (l.as_ref(), r.as_ref(), *op),
        (true, false) => (r.as_ref(), l.as_ref(), flip_rel(*op)),
        _ => return false,
    };
    let (inner, is_abs) = match lhs {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (&a[0], true),
        _ => (lhs, false),
    };
    let Some((a, b)) = trig_eq_verify_poles::linear_pi_arg(inner, var) else {
        return false;
    };
    if a.is_zero() {
        return false;
    }
    if is_abs {
        return extract_abs_bound(c, eff, a, b, bounds);
    }
    let closed = matches!(eff, RelOp::Ge | RelOp::Le);
    let is_lo = matches!(eff, RelOp::Gt | RelOp::Ge) ^ a.is_negative();
    let slot = if is_lo { &mut bounds.0 } else { &mut bounds.1 };
    lin_bound(c, &a, &b).is_some_and(|e| put_bound(slot, (e, closed), is_lo))
}

fn extract_abs_bound(c: &Expr, eff: RelOp, a: Rat, b: Rat, bounds: &mut Bounds) -> bool {
    let cl = eff == RelOp::Le;
    let ok = matches!(eff, RelOp::Lt | RelOp::Le) && cmp_ge(c, &Expr::int(0), cl) == Some(true);
    if !ok {
        return false;
    }
    let (a, b) = if a.is_negative() {
        (a.neg_val(), b.neg_val())
    } else {
        (a, b)
    };
    let neg_c = Expr::mul(vec![Expr::int(-1), c.clone()]);
    lin_bound(&neg_c, &a, &b).is_some_and(|e| put_bound(&mut bounds.0, (e, cl), true))
        && lin_bound(c, &a, &b).is_some_and(|e| put_bound(&mut bounds.1, (e, cl), false))
}

fn lin_bound(rhs: &Expr, a: &Rat, b: &Rat) -> Option<Expr> {
    let num = if b.is_zero() {
        rhs.clone()
    } else {
        Expr::add(vec![rhs.clone(), pi_mul(b.neg_val())])
    };
    let inv = a.checked_recip().ok()?;
    Some(if inv.is_one() {
        num
    } else {
        Expr::mul(vec![Expr::Rat(inv), num])
    })
}

fn put_bound(slot: &mut Option<BoundVal>, cand: BoundVal, is_lo: bool) -> bool {
    let Some(next) = (match slot.as_ref() {
        Some(cur) => tighter_bound(cand, cur, is_lo),
        None => Some(cand),
    }) else {
        return false;
    };
    *slot = Some(next);
    true
}

fn tighter_bound(a: BoundVal, b: &BoundVal, is_lo: bool) -> Option<BoundVal> {
    let ord = cmp_const_real(&a.0, &b.0)?;
    let pick_a = (if is_lo {
        ord == Ordering::Greater
    } else {
        ord == Ordering::Less
    }) || (ord == Ordering::Equal && !a.1 && b.1);
    Some(if pick_a { a } else { b.clone() })
}

fn flip_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

/// True when lower bound strictly exceeds upper bound (or equals it with an open end).
pub(crate) fn bounds_contradictory(bounds: &Bounds) -> Option<bool> {
    let (Some(lo), Some(hi)) = bounds else {
        return Some(false);
    };
    cmp_ge(&hi.0, &lo.0, lo.1 && hi.1).map(|ok| !ok)
}

/// True when constant `pt` satisfies all present bounds in `b`.
pub(crate) fn point_in_bounds(pt: &Expr, b: &Bounds) -> Option<bool> {
    let lo = b.0.as_ref().map_or(Some(true), |l| cmp_ge(pt, &l.0, l.1))?;
    let hi = b.1.as_ref().map_or(Some(true), |h| cmp_ge(&h.0, pt, h.1))?;
    Some(lo && hi)
}

/// Clamps `(le, ue)` (with inclusivity flags) to the finite box `[lo, hi]`.
pub(crate) fn clamp_pair(
    low: (&Endpoint, bool),
    high: (&Endpoint, bool),
    lo: &BoundVal,
    hi: &BoundVal,
) -> Option<Option<RawIv>> {
    let (l, lc) = match low.0 {
        Endpoint::NegInf => lo.clone(),
        Endpoint::PosInf => return Some(None),
        Endpoint::Finite(e) => tighter_bound((e.clone(), low.1), lo, true)?,
    };
    let (u, uc) = match high.0 {
        Endpoint::PosInf => hi.clone(),
        Endpoint::NegInf => return Some(None),
        Endpoint::Finite(e) => tighter_bound((e.clone(), high.1), hi, false)?,
    };
    Some(cmp_ge(&u, &l, lc && uc)?.then_some((l, lc, u, uc)))
}

/// Computes the exact integer range `k_min..=k_max` of shifts overlapping `[lo, hi]`.
///
/// Certifies via exact arithmetic that `k_min - 1` violates the lower bound and
/// `k_max + 1` violates the upper bound (while `k_min` and `k_max` satisfy them).
pub(crate) fn k_range_exact(
    low: (&Expr, bool),
    high: (&Expr, bool),
    per: &Expr,
    lo: &BoundVal,
    hi: &BoundVal,
) -> Option<(i64, i64)> {
    let ((low_b, low_c), (high_b, high_c)) = (low, high);
    cmp_ge(high_b, low_b, true)?.then_some(())?;
    let ((a_lo, _), (_, b_hi)) = (const_rat_interval(&lo.0)?, const_rat_interval(&hi.0)?);
    let ((lb_lo, _), (_, hb_hi), (p_lo, p_hi)) = (
        const_rat_interval(low_b)?,
        const_rat_interval(high_b)?,
        const_rat_interval(per)?,
    );
    p_lo.is_positive().then_some(())?;
    let (dl, dh) = (
        a_lo.checked_sub(&hb_hi).ok()?,
        b_hi.checked_sub(&lb_lo).ok()?,
    );
    let q_lo = dl
        .checked_div(if dl.is_negative() { &p_lo } else { &p_hi })
        .ok()?;
    let q_hi = dh
        .checked_div(if dh.is_negative() { &p_hi } else { &p_lo })
        .ok()?;
    let (k_lo, k_hi) = (floor_rat(&q_lo)?, ceil_rat(&q_hi)?);
    (k_hi.checked_sub(k_lo)? <= MAX_K_WINDOW).then_some(())?;
    let ok_lo = |k| cmp_ge(&shift_raw(high_b, per, k), &lo.0, lo.1 && high_c);
    let ok_hi = |k| cmp_ge(&hi.0, &shift_raw(low_b, per, k), hi.1 && low_c);
    let (mut k_min, mut k_max, mut n) = (k_lo, k_hi, 0);
    while n < MAX_K_WINDOW && ok_lo(k_min.checked_sub(1)?)? {
        k_min = k_min.checked_sub(1)?;
        n += 1;
    }
    while k_min <= k_hi.checked_add(1)? && !ok_lo(k_min)? {
        k_min = k_min.checked_add(1)?;
    }
    while n < MAX_K_WINDOW && ok_hi(k_max.checked_add(1)?)? {
        k_max = k_max.checked_add(1)?;
        n += 1;
    }
    while k_max >= k_lo.checked_sub(1)? && !ok_hi(k_max)? {
        k_max = k_max.checked_sub(1)?;
    }
    let certified = ok_lo(k_min)?
        && !ok_lo(k_min.checked_sub(1)?)?
        && ok_hi(k_max)?
        && !ok_hi(k_max.checked_add(1)?)?;
    certified.then_some((k_min, k_max))
}

/// Validates periodic families and folds their `pi`-periods into `lcm`.
pub(crate) fn parse_fams(
    fams: &[PeriodicFamily],
    var: &SymbolId,
    check_param: bool,
    lcm: &mut Rat,
) -> Option<Vec<(Expr, Rat)>> {
    let mut out = Vec::with_capacity(fams.len());
    for f in fams {
        let p = pi_only(&f.period)?;
        let ok = f.base.free_symbols().is_empty()
            && p.is_positive()
            && (!check_param || &f.param != var);
        ok.then_some(())?;
        *lcm = rat_lcm(lcm, &p)?;
        out.push((f.base.clone(), p));
    }
    Some(out)
}

/// Splits every `(base, period)` family modulo `lcm` and deduplicates (or rejects duplicates).
pub(crate) fn expand_fams(fams: &[(Expr, Rat)], lcm: &Rat, reject_dup: bool) -> Option<Vec<Expr>> {
    let mut out: Vec<Expr> = Vec::new();
    for (base, per) in fams {
        let q = lcm.checked_div(per).ok()?;
        let mult = q.is_integer().then(|| q.numer().to_i64()).flatten()?;
        (1..=MAX_SPLIT_MULT).contains(&mult).then_some(())?;
        let pe = pi_mul(per.clone());
        for r in 0..mult {
            let pt = shift_raw(base, &pe, r);
            if out.iter().any(|prev| congruent_mod(prev, &pt, lcm)) {
                if reject_dup {
                    return None;
                }
                continue;
            }
            out.push(pt);
        }
    }
    Some(out)
}

fn sorted_unique_pts(raw: &[RawIv], clm: &[RawIv]) -> Option<Vec<Expr>> {
    let mut pts: Vec<Expr> = raw
        .iter()
        .chain(clm)
        .flat_map(|(l, _, u, _)| [l.clone(), u.clone()])
        .collect();
    let mut bad = false;
    pts.sort_by(|x, y| {
        cmp_const_real(x, y).unwrap_or_else(|| {
            bad = true;
            Ordering::Equal
        })
    });
    if bad || pts.is_empty() {
        return None;
    }
    pts.dedup_by(|a, b| cmp_const_real(a, b) == Some(Ordering::Equal));
    Some(pts)
}

/// Checks exact point-set equality between clamped spans and a canonical `Interval` list.
pub(super) fn intervals_equal(raw: &[RawIv], claimed: &[Interval]) -> bool {
    let Some(clm) = claimed
        .iter()
        .map(|iv| match (iv.lower().endpoint(), iv.upper().endpoint()) {
            (Endpoint::Finite(l), Endpoint::Finite(u)) => Some((
                l.clone(),
                iv.lower().is_inclusive(),
                u.clone(),
                iv.upper().is_inclusive(),
            )),
            _ => None,
        })
        .collect::<Option<Vec<RawIv>>>()
    else {
        return false;
    };
    let Some(pts) = sorted_unique_pts(raw, &clm) else {
        return false;
    };
    let idx = |list: &[RawIv]| -> Option<Vec<(usize, usize, bool, bool)>> {
        list.iter()
            .map(|(l, lc, u, uc)| {
                let i = pts
                    .iter()
                    .position(|p| cmp_const_real(p, l) == Some(Ordering::Equal))?;
                let j = pts
                    .iter()
                    .position(|p| cmp_const_real(p, u) == Some(Ordering::Equal))?;
                Some((i, j, *lc, *uc))
            })
            .collect()
    };
    let (Some(ci), Some(ri)) = (idx(&clm), idx(raw)) else {
        return false;
    };
    let dis = ci
        .iter()
        .all(|&(i, j, lc, uc)| i < j || (i == j && lc && uc))
        && ci
            .windows(2)
            .all(|w| w[0].1 < w[1].0 || (w[0].1 == w[1].0 && !(w[0].3 || w[1].2)));
    let cov = |ls: &[(usize, usize, bool, bool)], k: usize, cell: bool| {
        ls.iter().any(|&(i, j, lc, uc)| {
            if cell {
                i <= k && k < j
            } else {
                (i < k && k < j) || (i == k && lc) || (j == k && uc)
            }
        })
    };
    dis && (0..pts.len()).all(|k| cov(&ri, k, false) == cov(&ci, k, false))
        && (0..pts.len().saturating_sub(1)).all(|k| cov(&ri, k, true) == cov(&ci, k, true))
}

fn floor_rat(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}

fn ceil_rat(r: &Rat) -> Option<i64> {
    let q = floor_rat(r)?;
    Some(if r.is_integer() { q } else { q.checked_add(1)? })
}
