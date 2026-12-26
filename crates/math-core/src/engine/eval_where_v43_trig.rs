//! Case F: Trigonometric quadrant filtering and candidate construction
//! for `eval_where(target, cond)`.

#![forbid(unsafe_code)]

#[path = "eval_where_v43_trig_eval.rs"]
mod eval;

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::verify::compare_verify;

use super::super::super::deriv_eval_v43::eval_closed_with_abs;
use super::super::{finalize_values, flatten_cond, push_unique_val};
use eval::{eval_trig_target, extract_scaled_var, pi_multiple_rat};

#[derive(Clone)]
pub(super) struct TrigState {
    pub(super) sin: QuadSurd,
    pub(super) cos: QuadSurd,
    pub(super) half_sin_sign: Option<i8>,
    pub(super) half_cos_sign: Option<i8>,
}

struct AngleBounds {
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
}

/// Solves trig quadrant & multiple/half-angle `eval_where` targets.
pub(crate) fn try_solve_trig(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    if eqs.len() != 1 {
        return Ok(None);
    }
    let Some((var, scale_k, kind, given_val)) = parse_trig_eq(&eqs[0])? else {
        return Ok(None);
    };
    let Some(base_cands) = build_trig_candidates(kind, &given_val)? else {
        return Ok(None);
    };
    let (bounds, trig_guards) = split_trig_guards(&guards, &var, &scale_k)?;
    let surviving = filter_trig_candidates(base_cands, &bounds, &trig_guards, &var, &scale_k)?;
    if surviving.is_empty() {
        return Ok(None);
    }
    let mut vals = Vec::new();
    for state in &surviving {
        let Some(v) = eval_trig_target(target, state, &var, &scale_k, 0)? else {
            return Ok(None);
        };
        push_unique_val(&mut vals, v);
    }
    Ok(finalize_values(input, MethodId::TrigStandard, vals, None))
}

fn parse_trig_eq(eq: &Expr) -> Result<Option<(SymbolId, Rat, FuncKind, QuadSurd)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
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
        let Some((var, k)) = extract_scaled_var(&args[0]) else {
            continue;
        };
        if !k.is_positive() {
            continue;
        }
        let rhs_c = eval_closed_with_abs(rhs)?;
        if let Some(val) = QuadSurd::try_from_expr(&rhs_c)? {
            return Ok(Some((var, k, *kind, val)));
        }
    }
    Ok(None)
}

fn build_trig_candidates(
    kind: FuncKind,
    val: &QuadSurd,
) -> Result<Option<Vec<(QuadSurd, QuadSurd)>>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let zero = QuadSurd::from_rat(&Rat::zero());
    let sq = val.checked_mul(val)?;
    match kind {
        FuncKind::Sin | FuncKind::Cos => {
            let rem = one.checked_sub(&sq)?;
            if !rem.b().is_zero() || rem.a().is_negative() {
                return Ok(None);
            }
            let other = QuadSurd::from_sqrt_rat(rem.a())?;
            let neg_other = zero.checked_sub(&other)?;
            let pairs = if kind == FuncKind::Sin {
                [(val.clone(), other), (val.clone(), neg_other)]
            } else {
                [(other, val.clone()), (neg_other, val.clone())]
            };
            let mut out = Vec::new();
            for p in pairs {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
            Ok(Some(out))
        }
        FuncKind::Tan | FuncKind::Cot => {
            let denom_sq = one.checked_add(&sq)?;
            if !denom_sq.b().is_zero() || !denom_sq.a().is_positive() {
                return Ok(None);
            }
            let hyp = QuadSurd::from_sqrt_rat(denom_sq.a())?;
            let (s_pos, c_pos) = if kind == FuncKind::Tan {
                (val.checked_div(&hyp)?, one.checked_div(&hyp)?)
            } else {
                (one.checked_div(&hyp)?, val.checked_div(&hyp)?)
            };
            let s_neg = zero.checked_sub(&s_pos)?;
            let c_neg = zero.checked_sub(&c_pos)?;
            Ok(Some(vec![(s_pos, c_pos), (s_neg, c_neg)]))
        }
        _ => Ok(None),
    }
}

fn split_trig_guards<'a>(
    guards: &'a [Expr],
    var: &SymbolId,
    scale_k: &Rat,
) -> Result<(AngleBounds, Vec<&'a Expr>), Unsupported> {
    let mut bounds = AngleBounds { lo: None, hi: None };
    let mut others = Vec::new();
    for g in guards {
        if let Some((is_lo, r_pi, strict)) = extract_pi_bound(g, var) {
            let scaled = r_pi
                .checked_mul(scale_k)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            if is_lo {
                bounds.lo = Some(tighten_bound(bounds.lo, (scaled, strict), true));
            } else {
                bounds.hi = Some(tighten_bound(bounds.hi, (scaled, strict), false));
            }
        } else {
            others.push(g);
        }
    }
    Ok((bounds, others))
}

fn tighten_bound(cur: Option<(Rat, bool)>, cand: (Rat, bool), is_lo: bool) -> (Rat, bool) {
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

fn filter_trig_candidates(
    cands: Vec<(QuadSurd, QuadSurd)>,
    bounds: &AngleBounds,
    trig_guards: &[&Expr],
    var: &SymbolId,
    scale_k: &Rat,
) -> Result<Vec<TrigState>, Unsupported> {
    let mut out = Vec::new();
    for (s, c) in cands {
        let (ok_bnd, hs, hc) = match_angle_bounds(&s, &c, bounds)?;
        if !ok_bnd {
            continue;
        }
        let state = TrigState {
            sin: s,
            cos: c,
            half_sin_sign: hs,
            half_cos_sign: hc,
        };
        let mut ok = true;
        for g in trig_guards {
            if !check_trig_guard(g, &state, var, scale_k)? {
                ok = false;
                break;
            }
        }
        if ok {
            out.push(state);
        }
    }
    Ok(out)
}

fn match_angle_bounds(
    s: &QuadSurd,
    c: &QuadSurd,
    bounds: &AngleBounds,
) -> Result<(bool, Option<i8>, Option<i8>), Unsupported> {
    let (Some((lo, lo_strict)), Some((hi, hi_strict))) = (&bounds.lo, &bounds.hi) else {
        return Ok((true, None, None));
    };
    let span = hi
        .checked_sub(lo)
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    if span.is_negative() || span > Rat::from_i64(2) {
        return Ok((false, None, None));
    }
    let sgn = (ord_to_i8(s.sign_real()?), ord_to_i8(c.sign_real()?));
    let (mut hs_set, mut hc_set, mut matched) = (BTreeSet::new(), BTreeSet::new(), false);
    for q in (floor_twice(lo) - 1)..=(floor_twice(hi) + 1) {
        let (qh, nh) = (half_rat(q)?, half_rat(q + 1)?);
        let in_pt =
            (qh > *lo || (qh == *lo && !*lo_strict)) && (qh < *hi || (qh == *hi && !*hi_strict));
        if in_pt && boundary_signs(q) == sgn {
            matched = true;
            record_half_signs(&qh, &mut hs_set, &mut hc_set);
        }
        let seg_lo = if qh > *lo { qh } else { lo.clone() };
        let seg_hi = if nh < *hi { nh } else { hi.clone() };
        if seg_lo < seg_hi && open_quadrant_signs(q) == sgn {
            matched = true;
            let mid = seg_lo
                .checked_add(&seg_hi)
                .and_then(|v| v.checked_div(&Rat::from_i64(2)))
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            record_half_signs(&mid, &mut hs_set, &mut hc_set);
        }
    }
    Ok((matched, unique_i8(hs_set), unique_i8(hc_set)))
}

fn record_half_signs(theta_over_pi: &Rat, hs_set: &mut BTreeSet<i8>, hc_set: &mut BTreeSet<i8>) {
    let (hs, hc) = half_angle_signs_at(theta_over_pi);
    hs_set.insert(hs);
    hc_set.insert(hc);
}

fn check_trig_guard(
    guard: &Expr,
    state: &TrigState,
    var: &SymbolId,
    scale_k: &Rat,
) -> Result<bool, Unsupported> {
    let Expr::Rel(op, l, r) = guard else {
        return Ok(false);
    };
    let (Some(lv), Some(rv)) = (
        eval_trig_target(l, state, var, scale_k, 0)?,
        eval_trig_target(r, state, var, scale_k, 0)?,
    ) else {
        return Ok(false);
    };
    let ord = match (QuadSurd::try_from_expr(&lv)?, QuadSurd::try_from_expr(&rv)?) {
        (Some(a), Some(b)) => a.cmp_real(&b)?,
        _ => match compare_verify::prove_real_ordering(&lv, &rv, 0) {
            Some(o) => o,
            None => return Ok(false),
        },
    };
    Ok(rel_ord_holds(*op, ord))
}

fn extract_pi_bound(guard: &Expr, var: &SymbolId) -> Option<(bool, Rat, bool)> {
    let Expr::Rel(op, l, r) = guard else {
        return None;
    };
    let strict = matches!(op, RelOp::Lt | RelOp::Gt);
    if !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return None;
    }
    if matches!(l.as_ref(), Expr::Symbol(s) if s == var)
        && let Some(rv) = pi_multiple_rat(r)
    {
        return Some((matches!(op, RelOp::Gt | RelOp::Ge), rv, strict));
    }
    if matches!(r.as_ref(), Expr::Symbol(s) if s == var)
        && let Some(lv) = pi_multiple_rat(l)
    {
        return Some((matches!(op, RelOp::Lt | RelOp::Le), lv, strict));
    }
    None
}

pub(super) fn half_rat(n: i64) -> Result<Rat, Unsupported> {
    Rat::new(Int::from_i64(n), Int::from_i64(2))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))
}

fn floor_twice(r: &Rat) -> i64 {
    let doubled = r
        .checked_mul(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::zero());
    let num = doubled.numer().to_i64().unwrap_or(0);
    let den = doubled.denom().to_i64().unwrap_or(1);
    num.div_euclid(den)
}

fn boundary_signs(q: i64) -> (i8, i8) {
    match q.rem_euclid(4) {
        0 => (0, 1),
        1 => (1, 0),
        2 => (0, -1),
        _ => (-1, 0),
    }
}

fn open_quadrant_signs(q: i64) -> (i8, i8) {
    match q.rem_euclid(4) {
        0 => (1, 1),
        1 => (1, -1),
        2 => (-1, -1),
        _ => (-1, 1),
    }
}

fn half_angle_signs_at(theta_over_pi: &Rat) -> (i8, i8) {
    let half = theta_over_pi
        .checked_div(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::zero());
    let doubled = half
        .checked_mul(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::zero());
    let q = floor_twice(&half);
    if doubled.is_integer() {
        boundary_signs(q)
    } else {
        open_quadrant_signs(q)
    }
}

fn unique_i8(set: BTreeSet<i8>) -> Option<i8> {
    (set.len() == 1).then(|| set.into_iter().next()).flatten()
}

fn ord_to_i8(ord: Ordering) -> i8 {
    match ord {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

fn rel_ord_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}
