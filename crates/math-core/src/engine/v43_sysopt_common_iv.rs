//! Interval algebra and 1-var polynomial sign-chart helpers for `v43_sysopt`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Endpoint, Expr, Interval, RelOp};
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::exact_cmp;

pub(super) fn cmp_endpoint(a: &Endpoint, b: &Endpoint) -> Option<Ordering> {
    match (a, b) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => {
            Some(Ordering::Equal)
        }
        (Endpoint::NegInf, _) | (_, Endpoint::PosInf) => Some(Ordering::Less),
        (Endpoint::PosInf, _) | (_, Endpoint::NegInf) => Some(Ordering::Greater),
        (Endpoint::Finite(x), Endpoint::Finite(y)) => exact_cmp(x, y),
    }
}

pub(super) fn intersect_pair(a: &Interval, b: &Interval) -> Option<Option<Interval>> {
    let lo = pick_tighter_lower(a.lower(), b.lower())?;
    let hi = pick_tighter_upper(a.upper(), b.upper())?;
    match cmp_endpoint(lo.endpoint(), hi.endpoint())? {
        Ordering::Less => Some(Interval::new(lo, hi).ok()),
        Ordering::Equal if lo.is_inclusive() && hi.is_inclusive() => {
            Some(Interval::new(lo, hi).ok())
        }
        _ => Some(None),
    }
}

fn pick_tighter_lower(a: &Bound, b: &Bound) -> Option<Bound> {
    Some(match cmp_endpoint(a.endpoint(), b.endpoint())? {
        Ordering::Greater => a.clone(),
        Ordering::Less => b.clone(),
        Ordering::Equal if !a.is_inclusive() => a.clone(),
        Ordering::Equal => b.clone(),
    })
}

fn pick_tighter_upper(a: &Bound, b: &Bound) -> Option<Bound> {
    Some(match cmp_endpoint(a.endpoint(), b.endpoint())? {
        Ordering::Less => a.clone(),
        Ordering::Greater => b.clone(),
        Ordering::Equal if !a.is_inclusive() => a.clone(),
        Ordering::Equal => b.clone(),
    })
}

pub(super) fn intersect_intervals(a: &[Interval], b: &[Interval]) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    for x in a {
        for y in b {
            if let Some(iv) = intersect_pair(x, y)? {
                out.push(iv);
            }
        }
    }
    union_intervals(out)
}

pub(super) fn union_intervals(mut ivs: Vec<Interval>) -> Option<Vec<Interval>> {
    if ivs.len() <= 1 {
        return Some(ivs);
    }
    for i in 0..ivs.len() {
        for j in (i + 1)..ivs.len() {
            if cmp_lower(ivs[i].lower(), ivs[j].lower())? == Ordering::Greater {
                ivs.swap(i, j);
            }
        }
    }
    let mut out: Vec<Interval> = Vec::new();
    for iv in ivs {
        if let Some(last) = out.last_mut()
            && bounds_touch(last.upper(), iv.lower())?
        {
            let new_hi = pick_wider_upper(last.upper(), iv.upper())?;
            *last = Interval::new(last.lower().clone(), new_hi).ok()?;
            continue;
        }
        out.push(iv);
    }
    Some(out)
}

fn bounds_touch(upper: &Bound, lower: &Bound) -> Option<bool> {
    Some(match cmp_endpoint(upper.endpoint(), lower.endpoint())? {
        Ordering::Greater => true,
        Ordering::Equal => upper.is_inclusive() || lower.is_inclusive(),
        Ordering::Less => false,
    })
}

fn pick_wider_upper(a: &Bound, b: &Bound) -> Option<Bound> {
    Some(match cmp_endpoint(a.endpoint(), b.endpoint())? {
        Ordering::Greater => a.clone(),
        Ordering::Less => b.clone(),
        Ordering::Equal if a.is_inclusive() => a.clone(),
        Ordering::Equal => b.clone(),
    })
}

fn cmp_lower(a: &Bound, b: &Bound) -> Option<Ordering> {
    let ord = cmp_endpoint(a.endpoint(), b.endpoint())?;
    if ord != Ordering::Equal {
        return Some(ord);
    }
    Some(b.is_inclusive().cmp(&a.is_inclusive()))
}

/// Solves a 1-variable polynomial inequality `poly(x) op 0` into canonical intervals.
pub(super) fn solve_poly_ineq(poly: &UniPoly, op: RelOp) -> Option<Vec<Interval>> {
    if poly.is_zero() {
        let holds = matches!(op, RelOp::Eq | RelOp::Le | RelOp::Ge);
        return Some(if holds {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        });
    }
    if poly.degree() == Some(0) {
        return Some(const_poly_ineq(poly, op));
    }
    let ext = real_roots(poly).ok()?;
    if ext.unresolved_real {
        return None;
    }
    let mut roots = ext.roots;
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            if exact_cmp(&roots[i].0, &roots[j].0)? == Ordering::Greater {
                roots.swap(i, j);
            }
        }
    }
    let lead_pos = poly.leading_coeff()?.is_positive();
    build_sign_chart_ivs(&roots, lead_pos, op)
}

fn const_poly_ineq(poly: &UniPoly, op: RelOp) -> Vec<Interval> {
    let c = poly.coeff(0);
    let holds = match op {
        RelOp::Eq => c.is_zero(),
        RelOp::Neq => !c.is_zero(),
        RelOp::Lt => c.is_negative(),
        RelOp::Le => !c.is_positive(),
        RelOp::Gt => c.is_positive(),
        RelOp::Ge => !c.is_negative(),
    };
    if holds {
        vec![Interval::all_reals()]
    } else {
        Vec::new()
    }
}

fn build_sign_chart_ivs(roots: &[(Expr, u8)], lead_pos: bool, op: RelOp) -> Option<Vec<Interval>> {
    let n = roots.len();
    let mut cell_pos = vec![false; n + 1];
    cell_pos[n] = lead_pos;
    for i in (0..n).rev() {
        cell_pos[i] = if roots[i].1 % 2 == 1 {
            !cell_pos[i + 1]
        } else {
            cell_pos[i + 1]
        };
    }
    let want_pos = matches!(op, RelOp::Gt | RelOp::Ge);
    let want_neg = matches!(op, RelOp::Lt | RelOp::Le);
    let mut out = Vec::new();
    for (idx, &is_pos) in cell_pos.iter().enumerate() {
        let ok = match op {
            RelOp::Neq => true,
            RelOp::Eq => false,
            _ => (is_pos && want_pos) || (!is_pos && want_neg),
        };
        if ok {
            let lo = if idx == 0 {
                Bound::neg_inf()
            } else {
                Bound::open(roots[idx - 1].0.clone())
            };
            let hi = if idx == n {
                Bound::pos_inf()
            } else {
                Bound::open(roots[idx].0.clone())
            };
            out.push(Interval::new(lo, hi).ok()?);
        }
    }
    if matches!(op, RelOp::Le | RelOp::Ge | RelOp::Eq) {
        for (rt, _) in roots {
            out.push(Interval::point(rt.clone()));
        }
    }
    union_intervals(out)
}

pub(super) fn point_in_intervals(pt: &Expr, ivs: &[Interval]) -> Option<bool> {
    for iv in ivs {
        let lo_ok = match iv.lower().endpoint() {
            Endpoint::NegInf => true,
            Endpoint::PosInf => false,
            Endpoint::Finite(a) => match exact_cmp(pt, a)? {
                Ordering::Greater => true,
                Ordering::Equal => iv.lower().is_inclusive(),
                Ordering::Less => false,
            },
        };
        let hi_ok = match iv.upper().endpoint() {
            Endpoint::PosInf => true,
            Endpoint::NegInf => false,
            Endpoint::Finite(b) => match exact_cmp(pt, b)? {
                Ordering::Less => true,
                Ordering::Equal => iv.upper().is_inclusive(),
                Ordering::Greater => false,
            },
        };
        if lo_ok && hi_ok {
            return Some(true);
        }
    }
    Some(false)
}
