//! Independent TCB interval algebra, quadratic inequality solver, and numeric probe.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Endpoint, Expr, Interval, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::numeric_eval;
use super::common::{v_cmp, v_quad_roots_rat};

pub(super) fn v_cmp_ep(a: &Endpoint, b: &Endpoint) -> Option<Ordering> {
    match (a, b) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => {
            Some(Ordering::Equal)
        }
        (Endpoint::NegInf, _) | (_, Endpoint::PosInf) => Some(Ordering::Less),
        (Endpoint::PosInf, _) | (_, Endpoint::NegInf) => Some(Ordering::Greater),
        (Endpoint::Finite(x), Endpoint::Finite(y)) => v_cmp(x, y),
    }
}

pub(super) fn v_intervals_equal(a: &[Interval], b: &[Interval]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let bound_eq = |x: &Bound, y: &Bound| -> bool {
        x.is_inclusive() == y.is_inclusive()
            && v_cmp_ep(x.endpoint(), y.endpoint()) == Some(Ordering::Equal)
    };
    a.iter()
        .zip(b)
        .all(|(x, y)| bound_eq(x.lower(), y.lower()) && bound_eq(x.upper(), y.upper()))
}

pub(super) fn v_intersect_pair(a: &Interval, b: &Interval) -> Option<Option<Interval>> {
    let lo = match v_cmp_ep(a.lower().endpoint(), b.lower().endpoint())? {
        Ordering::Greater => a.lower().clone(),
        Ordering::Less => b.lower().clone(),
        Ordering::Equal if !a.lower().is_inclusive() => a.lower().clone(),
        Ordering::Equal => b.lower().clone(),
    };
    let hi = match v_cmp_ep(a.upper().endpoint(), b.upper().endpoint())? {
        Ordering::Less => a.upper().clone(),
        Ordering::Greater => b.upper().clone(),
        Ordering::Equal if !a.upper().is_inclusive() => a.upper().clone(),
        Ordering::Equal => b.upper().clone(),
    };
    match v_cmp_ep(lo.endpoint(), hi.endpoint())? {
        Ordering::Less => Some(Interval::new(lo, hi).ok()),
        Ordering::Equal if lo.is_inclusive() && hi.is_inclusive() => {
            Some(Interval::new(lo, hi).ok())
        }
        _ => Some(None),
    }
}

pub(super) fn v_intersect_ivs(a: &[Interval], b: &[Interval]) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    for x in a {
        for y in b {
            if let Some(iv) = v_intersect_pair(x, y)? {
                out.push(iv);
            }
        }
    }
    v_union_ivs(out)
}

pub(super) fn v_union_ivs(mut ivs: Vec<Interval>) -> Option<Vec<Interval>> {
    if ivs.len() <= 1 {
        return Some(ivs);
    }
    for i in 0..ivs.len() {
        for j in (i + 1)..ivs.len() {
            let ord = v_cmp_ep(ivs[i].lower().endpoint(), ivs[j].lower().endpoint())?;
            let swap = ord == Ordering::Greater
                || (ord == Ordering::Equal
                    && !ivs[i].lower().is_inclusive()
                    && ivs[j].lower().is_inclusive());
            if swap {
                ivs.swap(i, j);
            }
        }
    }
    let mut out: Vec<Interval> = Vec::new();
    for iv in ivs {
        if let Some(last) = out.last_mut()
            && v_touch(last.upper(), iv.lower())?
        {
            let new_hi = v_wider_hi(last.upper(), iv.upper())?;
            *last = Interval::new(last.lower().clone(), new_hi).ok()?;
            continue;
        }
        out.push(iv);
    }
    Some(out)
}

fn v_touch(u: &Bound, l: &Bound) -> Option<bool> {
    Some(match v_cmp_ep(u.endpoint(), l.endpoint())? {
        Ordering::Greater => true,
        Ordering::Equal => u.is_inclusive() || l.is_inclusive(),
        Ordering::Less => false,
    })
}

fn v_wider_hi(a: &Bound, b: &Bound) -> Option<Bound> {
    Some(match v_cmp_ep(a.endpoint(), b.endpoint())? {
        Ordering::Greater => a.clone(),
        Ordering::Less => b.clone(),
        Ordering::Equal if a.is_inclusive() => a.clone(),
        Ordering::Equal => b.clone(),
    })
}

/// Independently solves `a*x^2 + b*x + c op 0` (or linear/const) over `R` into intervals.
pub(super) fn v_solve_quad_ineq(poly: &UniPoly, op: RelOp) -> Option<Vec<Interval>> {
    if poly.is_zero() {
        let ok = matches!(op, RelOp::Eq | RelOp::Le | RelOp::Ge);
        return Some(if ok {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        });
    }
    let deg = poly.degree()?;
    if deg > 2 {
        return None;
    }
    if deg == 0 {
        return Some(v_const_ineq(&poly.coeff(0), op));
    }
    let a = if deg == 2 { poly.coeff(2) } else { Rat::zero() };
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let mut rts = v_quad_roots_rat(&a, &b, &c)?;
    if rts.len() == 2 && v_cmp(&rts[0], &rts[1])? == Ordering::Greater {
        rts.swap(0, 1);
    }
    let lead_pos = poly.leading_coeff()?.is_positive();
    let mults = if deg == 2 && rts.len() == 1 {
        vec![2u8]
    } else {
        vec![1u8; rts.len()]
    };
    v_sign_chart_ivs(&rts, &mults, lead_pos, op)
}

fn v_const_ineq(c: &Rat, op: RelOp) -> Vec<Interval> {
    let ok = match op {
        RelOp::Eq => c.is_zero(),
        RelOp::Neq => !c.is_zero(),
        RelOp::Lt => c.is_negative(),
        RelOp::Le => !c.is_positive(),
        RelOp::Gt => c.is_positive(),
        RelOp::Ge => !c.is_negative(),
    };
    if ok {
        vec![Interval::all_reals()]
    } else {
        Vec::new()
    }
}

fn v_sign_chart_ivs(
    rts: &[Expr],
    mults: &[u8],
    lead_pos: bool,
    op: RelOp,
) -> Option<Vec<Interval>> {
    let n = rts.len();
    let mut pos = vec![false; n + 1];
    pos[n] = lead_pos;
    for i in (0..n).rev() {
        pos[i] = if mults[i] % 2 == 1 {
            !pos[i + 1]
        } else {
            pos[i + 1]
        };
    }
    let want_p = matches!(op, RelOp::Gt | RelOp::Ge);
    let want_n = matches!(op, RelOp::Lt | RelOp::Le);
    let mut out = Vec::new();
    for (idx, &is_p) in pos.iter().enumerate() {
        let ok = match op {
            RelOp::Neq => true,
            RelOp::Eq => false,
            _ => (is_p && want_p) || (!is_p && want_n),
        };
        if ok {
            let lo = if idx == 0 {
                Bound::neg_inf()
            } else {
                Bound::open(rts[idx - 1].clone())
            };
            let hi = if idx == n {
                Bound::pos_inf()
            } else {
                Bound::open(rts[idx].clone())
            };
            out.push(Interval::new(lo, hi).ok()?);
        }
    }
    if matches!(op, RelOp::Le | RelOp::Ge | RelOp::Eq) {
        for r in rts {
            out.push(Interval::point(r.clone()));
        }
    }
    v_union_ivs(out)
}

/// Deterministic numeric adversarial probe on `[lo, hi]`: returns `false` if any point beats `val`.
pub(super) fn v_probe_1d_opt(
    obj: &Expr,
    var: &SymbolId,
    lo: f64,
    hi: f64,
    is_min: bool,
    val_f64: f64,
) -> bool {
    if !lo.is_finite() || !hi.is_finite() || !val_f64.is_finite() || hi < lo {
        return false;
    }
    let tol = 1e-7 * (1.0 + val_f64.abs());
    let steps = 40usize;
    for i in 0..=steps {
        let t = (i as f64) / (steps as f64);
        let x = lo + t * (hi - lo);
        if let Some(y) = numeric_eval::eval_at(obj, var, x) {
            if is_min && y < val_f64 - tol {
                return false;
            }
            if !is_min && y > val_f64 + tol {
                return false;
            }
        }
    }
    true
}
