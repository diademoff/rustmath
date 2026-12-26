//! Independent TCB verification for Case F (trigonometric quadrant filtering
//! and Pythagorean candidate construction for `eval_where`).

#![forbid(unsafe_code)]

#[path = "eval_where_v43_verify_trig_eval.rs"]
mod trig_eval;

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::super::{compare_verify, exact_eval};
use super::super::{
    ClaimedValues, claimed_matches_vals, flatten_cond_tcb, half_rat_tcb, pi_multiple_rat_tcb,
    push_unique_tcb, quad_surd_const_tcb,
};
use trig_eval::{eval_trig_tcb, extract_scaled_var_tcb};

pub(super) struct TrigStateTcb {
    pub(super) sin: QuadSurd,
    pub(super) cos: QuadSurd,
    pub(super) half_sin: Option<i8>,
    pub(super) half_cos: Option<i8>,
}

struct BoundsTcb {
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
}

/// Independently verifies Case F trig `eval_where` claims.
pub(super) fn check_trig(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    let (eqs, guards) = flatten_cond_tcb(cond);
    if eqs.len() != 1 {
        return false;
    }
    let Some((var, scale_k, kind, val)) = parse_trig_eq_tcb(&eqs[0]) else {
        return false;
    };
    let Some(cands) = build_cands_tcb(kind, &val) else {
        return false;
    };
    let Some((bounds, trig_guards)) = split_guards_tcb(&guards, &var, &scale_k) else {
        return false;
    };
    let states = filter_cands_tcb(cands, &bounds, &trig_guards, &var, &scale_k);
    if states.is_empty() {
        return false;
    }
    let mut expected = Vec::new();
    for st in &states {
        let Some(v) = eval_trig_tcb(target, st, &var, &scale_k, 0) else {
            return false;
        };
        push_unique_tcb(&mut expected, v);
    }
    claimed_matches_vals(claimed, &expected)
}

fn parse_trig_eq_tcb(eq: &Expr) -> Option<(SymbolId, Rat, FuncKind, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    for (side, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Func(kind, args) = side else {
            continue;
        };
        if !matches!(
            kind,
            FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot
        ) || args.len() != 1
        {
            continue;
        }
        let Some((var, k)) = extract_scaled_var_tcb(&args[0]) else {
            continue;
        };
        if k.is_positive()
            && let Some(val) = quad_surd_const_tcb(rhs)
        {
            return Some((var, k, *kind, val));
        }
    }
    None
}

fn build_cands_tcb(kind: FuncKind, val: &QuadSurd) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    let one = QuadSurd::from_rat(&Rat::one());
    let zero = QuadSurd::from_rat(&Rat::zero());
    let sq = val.checked_mul(val).ok()?;
    match kind {
        FuncKind::Sin | FuncKind::Cos => {
            let rem = one.checked_sub(&sq).ok()?;
            if !rem.b().is_zero() || rem.a().is_negative() {
                return None;
            }
            let other = QuadSurd::from_sqrt_rat(rem.a()).ok()?;
            let neg = zero.checked_sub(&other).ok()?;
            let pairs = if kind == FuncKind::Sin {
                [(val.clone(), other), (val.clone(), neg)]
            } else {
                [(other, val.clone()), (neg, val.clone())]
            };
            let mut out = Vec::new();
            for p in pairs {
                let pyth =
                    p.0.checked_mul(&p.0)
                        .ok()?
                        .checked_add(&p.1.checked_mul(&p.1).ok()?)
                        .ok()?;
                if pyth == one && !out.contains(&p) {
                    out.push(p);
                }
            }
            Some(out)
        }
        FuncKind::Tan | FuncKind::Cot => {
            let dsq = one.checked_add(&sq).ok()?;
            if !dsq.b().is_zero() || !dsq.a().is_positive() {
                return None;
            }
            let hyp = QuadSurd::from_sqrt_rat(dsq.a()).ok()?;
            let (sp, cp) = if kind == FuncKind::Tan {
                (val.checked_div(&hyp).ok()?, one.checked_div(&hyp).ok()?)
            } else {
                (one.checked_div(&hyp).ok()?, val.checked_div(&hyp).ok()?)
            };
            let (sn, cn) = (zero.checked_sub(&sp).ok()?, zero.checked_sub(&cp).ok()?);
            Some(vec![(sp, cp), (sn, cn)])
        }
        _ => None,
    }
}

fn split_guards_tcb<'a>(
    guards: &'a [Expr],
    var: &SymbolId,
    scale_k: &Rat,
) -> Option<(BoundsTcb, Vec<&'a Expr>)> {
    let mut bnd = BoundsTcb { lo: None, hi: None };
    let mut others = Vec::new();
    for g in guards {
        if let Some((is_lo, r_pi, strict)) = extract_pi_bound_tcb(g, var) {
            let sc = r_pi.checked_mul(scale_k).ok()?;
            if is_lo {
                bnd.lo = Some(tighten_tcb(bnd.lo, (sc, strict), true));
            } else {
                bnd.hi = Some(tighten_tcb(bnd.hi, (sc, strict), false));
            }
        } else {
            others.push(g);
        }
    }
    Some((bnd, others))
}

fn tighten_tcb(cur: Option<(Rat, bool)>, cand: (Rat, bool), is_lo: bool) -> (Rat, bool) {
    let Some(prev) = cur else {
        return cand;
    };
    let better = if is_lo {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    match cand.0.cmp(&prev.0) {
        ord if ord == better => cand,
        Ordering::Equal => (cand.0, prev.1 || cand.1),
        _ => prev,
    }
}

fn filter_cands_tcb(
    cands: Vec<(QuadSurd, QuadSurd)>,
    bnd: &BoundsTcb,
    trig_guards: &[&Expr],
    var: &SymbolId,
    scale_k: &Rat,
) -> Vec<TrigStateTcb> {
    let mut out = Vec::new();
    for (s, c) in cands {
        let Some((ok, hs, hc)) = match_bounds_tcb(&s, &c, bnd) else {
            continue;
        };
        if !ok {
            continue;
        }
        let st = TrigStateTcb {
            sin: s,
            cos: c,
            half_sin: hs,
            half_cos: hc,
        };
        if trig_guards
            .iter()
            .all(|g| check_trig_guard_tcb(g, &st, var, scale_k))
        {
            out.push(st);
        }
    }
    out
}

fn match_bounds_tcb(
    s: &QuadSurd,
    c: &QuadSurd,
    bnd: &BoundsTcb,
) -> Option<(bool, Option<i8>, Option<i8>)> {
    let (Some((lo, lo_s)), Some((hi, hi_s))) = (&bnd.lo, &bnd.hi) else {
        return Some((true, None, None));
    };
    let span = hi.checked_sub(lo).ok()?;
    if span.is_negative() || span > Rat::from_i64(2) {
        return Some((false, None, None));
    }
    let sgn = (ord_i8(s.sign_real().ok()?), ord_i8(c.sign_real().ok()?));
    let (mut hs, mut hc, mut ok) = (BTreeSet::new(), BTreeSet::new(), false);
    for q in (floor_twice_tcb(lo) - 1)..=(floor_twice_tcb(hi) + 1) {
        let (qh, nh) = (half_rat_tcb(q)?, half_rat_tcb(q + 1)?);
        let in_pt = (qh > *lo || (qh == *lo && !*lo_s)) && (qh < *hi || (qh == *hi && !*hi_s));
        if in_pt && bnd_signs_tcb(q) == sgn {
            ok = true;
            record_half_tcb(&qh, &mut hs, &mut hc);
        }
        let seg_lo = if qh > *lo { qh } else { lo.clone() };
        let seg_hi = if nh < *hi { nh } else { hi.clone() };
        if seg_lo < seg_hi && quad_signs_tcb(q) == sgn {
            ok = true;
            let mid = seg_lo
                .checked_add(&seg_hi)
                .ok()?
                .checked_div(&Rat::from_i64(2))
                .ok()?;
            record_half_tcb(&mid, &mut hs, &mut hc);
        }
    }
    Some((
        ok,
        (hs.len() == 1).then(|| hs.into_iter().next()).flatten(),
        (hc.len() == 1).then(|| hc.into_iter().next()).flatten(),
    ))
}

fn record_half_tcb(theta_over_pi: &Rat, hs: &mut BTreeSet<i8>, hc: &mut BTreeSet<i8>) {
    let (a, b) = half_signs_tcb(theta_over_pi);
    hs.insert(a);
    hc.insert(b);
}

fn check_trig_guard_tcb(guard: &Expr, st: &TrigStateTcb, var: &SymbolId, scale_k: &Rat) -> bool {
    let Expr::Rel(op, l, r) = guard else {
        return false;
    };
    let (Some(lv), Some(rv)) = (
        eval_trig_tcb(l, st, var, scale_k, 0),
        eval_trig_tcb(r, st, var, scale_k, 0),
    ) else {
        return false;
    };
    let ord = match (
        exact_eval::constant_expr_value(&lv),
        exact_eval::constant_expr_value(&rv),
    ) {
        (Some(a), Some(b)) => a.cmp_real(&b).ok(),
        _ => compare_verify::prove_real_ordering(&lv, &rv, 0),
    };
    ord.is_some_and(|o| match op {
        RelOp::Eq => o == Ordering::Equal,
        RelOp::Neq => o != Ordering::Equal,
        RelOp::Lt => o == Ordering::Less,
        RelOp::Le => o != Ordering::Greater,
        RelOp::Gt => o == Ordering::Greater,
        RelOp::Ge => o != Ordering::Less,
    })
}

fn extract_pi_bound_tcb(guard: &Expr, var: &SymbolId) -> Option<(bool, Rat, bool)> {
    let Expr::Rel(op, l, r) = guard else {
        return None;
    };
    let strict = matches!(op, RelOp::Lt | RelOp::Gt);
    if !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return None;
    }
    if matches!(l.as_ref(), Expr::Symbol(s) if s == var)
        && let Some(rv) = pi_multiple_rat_tcb(r)
    {
        return Some((matches!(op, RelOp::Gt | RelOp::Ge), rv, strict));
    }
    if matches!(r.as_ref(), Expr::Symbol(s) if s == var)
        && let Some(lv) = pi_multiple_rat_tcb(l)
    {
        return Some((matches!(op, RelOp::Lt | RelOp::Le), lv, strict));
    }
    None
}

fn floor_twice_tcb(r: &Rat) -> i64 {
    let d = r
        .checked_mul(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::zero());
    d.numer()
        .to_i64()
        .unwrap_or(0)
        .div_euclid(d.denom().to_i64().unwrap_or(1))
}

fn bnd_signs_tcb(q: i64) -> (i8, i8) {
    match q.rem_euclid(4) {
        0 => (0, 1),
        1 => (1, 0),
        2 => (0, -1),
        _ => (-1, 0),
    }
}

fn quad_signs_tcb(q: i64) -> (i8, i8) {
    match q.rem_euclid(4) {
        0 => (1, 1),
        1 => (1, -1),
        2 => (-1, -1),
        _ => (-1, 1),
    }
}

fn half_signs_tcb(theta_over_pi: &Rat) -> (i8, i8) {
    let half = theta_over_pi
        .checked_div(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::zero());
    let q = floor_twice_tcb(&half);
    if half
        .checked_mul(&Rat::from_i64(2))
        .is_ok_and(|v| v.is_integer())
    {
        bnd_signs_tcb(q)
    } else {
        quad_signs_tcb(q)
    }
}

fn ord_i8(ord: Ordering) -> i8 {
    match ord {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}
