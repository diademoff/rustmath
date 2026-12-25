//! Intersect two affine rays (opposite or same direction) over one real parameter.
use super::{
    Branch, MultiPoly as P, branch, condition, flip, guard, obligation_for, relation,
    substitute_parameters,
};
use crate::ast::{Answer, BaseSet, Bound, Expr, Interval, RelOp, SymbolId};
use crate::canon::canon;

fn endpoint(row: &Expr, x: &SymbolId) -> Option<(RelOp, P)> {
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(row) {
        return None;
    }
    let (op, l, r) = relation(row)?;
    let p = P::from_expr(l)
        .ok()??
        .checked_sub(&P::from_expr(r).ok()??)
        .ok()?;
    if p.degree_in(x) != 1 {
        return None;
    }
    let terms = p.coeffs_in(x);
    let a = terms.get(&1)?.as_constant()?;
    let b = terms.get(&0).cloned().unwrap_or_else(P::zero);
    let root = b.checked_scale(&a.checked_recip().ok()?.neg_val()).ok()?;
    Some((if a.is_negative() { flip(op) } else { op }, root))
}

fn is_lower(op: RelOp) -> bool {
    matches!(op, RelOp::Ge | RelOp::Gt)
}

fn is_closed(op: RelOp) -> bool {
    matches!(op, RelOp::Ge | RelOp::Le)
}

pub(super) fn intersection(rows: &[Expr], x: &SymbolId) -> Option<Vec<Branch>> {
    if rows.len() == 2 {
        let (a, b) = (&rows[0], &rows[1]);
        if let Some(branches) = param_guard_and_ray(a, b, x) {
            return Some(branches);
        }
        if let Some(branches) = param_guard_and_ray(b, a, x) {
            return Some(branches);
        }
        let (r1, r2) = (endpoint(a, x)?, endpoint(b, x)?);
        return two_ray_intersection(r1, r2, x);
    }
    if rows.len() == 3 {
        return three_row_intersection(rows, x);
    }
    None
}

fn two_ray_intersection(r1: (RelOp, P), r2: (RelOp, P), x: &SymbolId) -> Option<Vec<Branch>> {
    if !matches!(r1.0, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge)
        || !matches!(r2.0, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge)
    {
        return None;
    }
    if is_lower(r1.0) == is_lower(r2.0) {
        return same_direction(r1, r2, x);
    }
    opposite_direction(r1, r2, x)
}

/// Handles `{param_cond, linear_ray(x, param)}` such as `{x < 3, x > a}` solved for `a`.
fn param_guard_and_ray(guard_row: &Expr, ray_row: &Expr, x: &SymbolId) -> Option<Vec<Branch>> {
    if guard_row.free_symbols().contains(x) {
        return None;
    }
    let (gop, gl, gr) = relation(guard_row)?;
    if !matches!(gop, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return None;
    }
    let gp = P::from_expr(gl)
        .ok()??
        .checked_sub(&P::from_expr(gr).ok()??)
        .ok()?;
    let param = gp.to_expr().free_symbols().into_iter().next()?;
    if gp.degree_in(&param) != 1 || gp.to_expr().free_symbols().len() != 1 {
        return None;
    }
    let (rop, root) = endpoint(ray_row, x)?;
    if !matches!(rop, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) || root.degree_in(&param) > 1 {
        return None;
    }
    let mut branches = Vec::new();
    for sign in [RelOp::Lt, RelOp::Eq, RelOp::Gt] {
        let cond = condition(vec![guard(sign, &gp).ok()?]);
        let active = matches!(
            (gop, sign),
            (RelOp::Lt, RelOp::Lt)
                | (RelOp::Gt, RelOp::Gt)
                | (RelOp::Le, RelOp::Lt | RelOp::Eq)
                | (RelOp::Ge, RelOp::Gt | RelOp::Eq)
        );
        let answer = if active {
            let e = canon(&substitute_parameters(&root.to_expr(), &cond)).ok()?;
            let bound = if is_closed(rop) {
                Bound::closed(e)
            } else {
                Bound::open(e)
            };
            let iv = if is_lower(rop) {
                Interval::new(bound, Bound::pos_inf()).ok()?
            } else {
                Interval::new(Bound::neg_inf(), bound).ok()?
            };
            Answer::IntervalSet {
                var: x.clone(),
                intervals: vec![iv],
            }
        } else {
            Answer::NoSolution {
                base_set: BaseSet::Real,
            }
        };
        let proof = obligation_for(&answer);
        branches.push(branch(cond, answer, proof));
    }
    Some(branches)
}

/// Handles 3-row parametric affine ray systems by intersecting two constant-endpoint rays first.
fn three_row_intersection(rows: &[Expr], x: &SymbolId) -> Option<Vec<Branch>> {
    let mut const_rays = Vec::new();
    let mut param_rays = Vec::new();
    for row in rows {
        let r = endpoint(row, x)?;
        if r.1.to_expr().free_symbols().is_empty() {
            const_rays.push(r);
        } else {
            param_rays.push(r);
        }
    }
    if const_rays.len() != 2 || param_rays.len() != 1 {
        return None;
    }
    let (c1, c2) = (&const_rays[0], &const_rays[1]);
    if is_lower(c1.0) != is_lower(c2.0) {
        return None;
    }
    let v1 = c1.1.as_constant()?;
    let v2 = c2.1.as_constant()?;
    let lower = is_lower(c1.0);
    let tighter = match (lower, v1.cmp(v2)) {
        (true, core::cmp::Ordering::Greater) | (false, core::cmp::Ordering::Less) => c1.clone(),
        (true, core::cmp::Ordering::Less) | (false, core::cmp::Ordering::Greater) => c2.clone(),
        (_, core::cmp::Ordering::Equal) => {
            let op = if is_closed(c1.0) && is_closed(c2.0) {
                c1.0
            } else if lower {
                RelOp::Gt
            } else {
                RelOp::Lt
            };
            (op, c1.1.clone())
        }
    };
    two_ray_intersection(tighter, param_rays.remove(0), x)
}

fn opposite_direction(mut lo: (RelOp, P), mut hi: (RelOp, P), x: &SymbolId) -> Option<Vec<Branch>> {
    if !is_lower(lo.0) {
        std::mem::swap(&mut lo, &mut hi);
    }
    let width = hi.1.checked_sub(&lo.1).ok()?;
    let param = width.to_expr().free_symbols().into_iter().next()?;
    if width.degree_in(&param) != 1 || lo.1.degree_in(&param) > 1 || hi.1.degree_in(&param) > 1 {
        return None;
    }
    let mut branches = vec![];
    for sign in [RelOp::Lt, RelOp::Eq, RelOp::Gt] {
        let cond = condition(vec![guard(sign, &width).ok()?]);
        let answer =
            if sign == RelOp::Gt || (sign == RelOp::Eq && is_closed(lo.0) && is_closed(hi.0)) {
                let bound = |(op, p): &(RelOp, P)| {
                    let e = canon(&substitute_parameters(&p.to_expr(), &cond)).ok()?;
                    Some(if is_closed(*op) {
                        Bound::closed(e)
                    } else {
                        Bound::open(e)
                    })
                };
                Answer::IntervalSet {
                    var: x.clone(),
                    intervals: vec![Interval::new(bound(&lo)?, bound(&hi)?).ok()?],
                }
            } else {
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                }
            };
        let proof = obligation_for(&answer);
        branches.push(branch(cond, answer, proof));
    }
    Some(branches)
}

fn same_direction(r1: (RelOp, P), r2: (RelOp, P), x: &SymbolId) -> Option<Vec<Branch>> {
    let lower = is_lower(r1.0);
    let diff = r1.1.checked_sub(&r2.1).ok()?;
    let param = diff.to_expr().free_symbols().into_iter().next()?;
    if diff.degree_in(&param) != 1 || r1.1.degree_in(&param) > 1 || r2.1.degree_in(&param) > 1 {
        return None;
    }
    let mut branches = vec![];
    for sign in [RelOp::Lt, RelOp::Eq, RelOp::Gt] {
        let cond = condition(vec![guard(sign, &diff).ok()?]);
        // For lower rays: max(r1, r2); for upper rays: min(r1, r2).
        let (winner_poly, closed) = match (lower, sign) {
            (true, RelOp::Gt) | (false, RelOp::Lt) => (&r1.1, is_closed(r1.0)),
            (true, RelOp::Lt) | (false, RelOp::Gt) => (&r2.1, is_closed(r2.0)),
            (_, RelOp::Eq) => (&r1.1, is_closed(r1.0) && is_closed(r2.0)),
            _ => return None,
        };
        let e = canon(&substitute_parameters(&winner_poly.to_expr(), &cond)).ok()?;
        let bound = if closed {
            Bound::closed(e)
        } else {
            Bound::open(e)
        };
        let iv = if lower {
            Interval::new(bound, Bound::pos_inf()).ok()?
        } else {
            Interval::new(Bound::neg_inf(), bound).ok()?
        };
        let answer = Answer::IntervalSet {
            var: x.clone(),
            intervals: vec![iv],
        };
        let proof = obligation_for(&answer);
        branches.push(branch(cond, answer, proof));
    }
    Some(branches)
}
