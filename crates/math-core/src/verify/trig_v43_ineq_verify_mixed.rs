//! Independent TCB verifier for Route 5B bounded-box mixed trig/sqrt
//! `IntervalSet` inequalities (`Confidence::Numeric`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    BaseSet, Confidence, Constraint, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId,
    VerifyFailure,
};
use crate::poly::unipoly::UniPoly;

use super::super::{
    domain_check, interval_roots, numeric_eval, obligations::VerificationContext, sturm,
};
use super::cell_eval::eval_rel_f64;
use super::eval_util::{flatten_mul, flip_op, has_var_trig};

const GRID_POINTS: usize = 97;
const EPS: f64 = 1e-7;

struct FinSeg {
    lo: f64,
    hi: f64,
    lo_c: bool,
    hi_c: bool,
}

/// Independent TCB verifier for Route 5B bounded-box mixed trig/sqrt `IntervalSet`.
pub(super) fn verify_bounded_mixed(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<Result<Confidence, VerifyFailure>> {
    let (prod, eff_op) = if *right == Expr::int(0) {
        (left, op)
    } else if *left == Expr::int(0) {
        (right, flip_op(op))
    } else {
        return None;
    };
    let rad_p = extract_tcb_sqrt_poly(prod, var)?;
    if !rad_p.coeff(2).is_negative() {
        return None;
    }
    let rs = interval_roots::roots_of(&rad_p)?;
    if sturm::real_root_count(&rad_p) != Ok(rs.len()) || rs.len() != 2 {
        return None;
    }
    let sorted = interval_roots::sorted_critical(rs)?;
    let (box_lo, box_hi) = (
        numeric_eval::numeric_value(&sorted[0].to_expr())?,
        numeric_eval::numeric_value(&sorted[1].to_expr())?,
    );
    let err = VerifyFailure::IntervalSignMismatch;
    let Some(segs) = finite_segs_in_box(intervals, box_lo, box_hi) else {
        return Some(Err(err));
    };
    let mut req = BTreeSet::new();
    domain_check::collect_required(ctx.original_problem, BaseSet::Real, &mut req);
    let ok = check_mixed_cells_and_grid(eff_op, prod, var, &req, &segs, box_lo, box_hi);
    Some(ok.then_some(Confidence::Numeric).ok_or(err))
}

fn check_mixed_cells_and_grid(
    eff_op: RelOp,
    prod: &Expr,
    var: &SymbolId,
    req: &BTreeSet<Constraint>,
    segs: &[FinSeg],
    box_lo: f64,
    box_hi: f64,
) -> bool {
    let zero = Expr::int(0);
    let mut crits = vec![box_lo, box_hi];
    for s in segs {
        crits.push(s.lo);
        crits.push(s.hi);
        let lo_h = eval_rel_f64(eff_op, prod, &zero, var, s.lo, req);
        let hi_h = eval_rel_f64(eff_op, prod, &zero, var, s.hi, req);
        if lo_h != Some(in_finite_segs(segs, s.lo))
            || hi_h != Some(in_finite_segs(segs, s.hi))
            || (s.lo_c && lo_h != Some(true))
            || (s.hi_c && hi_h != Some(true))
        {
            return false;
        }
    }
    crits.sort_by(f64::total_cmp);
    crits.dedup_by(|a, b| (*a - *b).abs() < 1e-6);
    for w in crits.windows(2) {
        for frac in [0.25, 0.5, 0.75] {
            let x = w[0] + frac * (w[1] - w[0]);
            if eval_rel_f64(eff_op, prod, &zero, var, x, req) != Some(in_finite_segs(segs, x)) {
                return false;
            }
        }
    }
    (0..GRID_POINTS).all(|i| {
        let x = box_lo + ((i as f64) + 0.37) * (box_hi - box_lo) / (GRID_POINTS as f64);
        crits.iter().any(|&c| (x - c).abs() < 1e-4)
            || eval_rel_f64(eff_op, prod, &zero, var, x, req) == Some(in_finite_segs(segs, x))
    })
}

fn extract_tcb_sqrt_poly(expr: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    if fs.len() < 2 || !has_var_trig(expr, var) {
        return None;
    }
    for f in fs {
        let inner = match f {
            Expr::Pow(b, e) if **e == Expr::int(-1) => b.as_ref(),
            other => other,
        };
        if let Expr::Func(FuncKind::Sqrt, a) = inner
            && a.len() == 1
            && !has_var_trig(&a[0], var)
            && let Ok(Some(p)) = UniPoly::from_expr(&a[0], var)
            && p.degree() == Some(2)
        {
            return Some(p);
        }
    }
    None
}

fn finite_segs_in_box(intervals: &[Interval], box_lo: f64, box_hi: f64) -> Option<Vec<FinSeg>> {
    let mut segs = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let (Endpoint::Finite(le), Endpoint::Finite(he)) =
            (iv.lower().endpoint(), iv.upper().endpoint())
        else {
            return None;
        };
        let (lo, hi) = (
            numeric_eval::numeric_value(le)?,
            numeric_eval::numeric_value(he)?,
        );
        let deg = (hi - lo).abs() <= EPS;
        if hi < lo - EPS
            || lo < box_lo - EPS
            || hi > box_hi + EPS
            || (deg && !(iv.lower().is_inclusive() && iv.upper().is_inclusive()))
        {
            return None;
        }
        segs.push(FinSeg {
            lo,
            hi,
            lo_c: iv.lower().is_inclusive(),
            hi_c: iv.upper().is_inclusive(),
        });
    }
    for pair in segs.windows(2) {
        if pair[1].lo < pair[0].hi - EPS
            || ((pair[1].lo - pair[0].hi).abs() <= EPS && (pair[0].hi_c || pair[1].lo_c))
        {
            return None;
        }
    }
    Some(segs)
}

fn in_finite_segs(segs: &[FinSeg], x: f64) -> bool {
    segs.iter().any(|s| {
        let near_lo = (x - s.lo).abs() <= EPS;
        let near_hi = (x - s.hi).abs() <= EPS;
        if near_lo && near_hi {
            s.lo_c && s.hi_c
        } else if near_lo {
            s.lo_c
        } else if near_hi {
            s.hi_c
        } else {
            x > s.lo && x < s.hi
        }
    })
}
