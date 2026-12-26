//! Exact Sturm-certified symbolic TCB verification for piecewise-abs relations
//! and shared exact interval-matching helpers for `v43_lograd_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId,
};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{domain_check, exact_eval, interval_roots, interval_scan, rational_eval, sturm};
use super::{exact_mono, exact_trans, rel_holds_ord};

/// Attempts an exact symbolic proof (`Confidence::Proved`).
/// Returns `Some(true)` if certified, `Some(false)` on proven contradiction,
/// or `None` when the expression is outside the exact symbolic subset.
pub(super) fn try_verify_exact(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<bool> {
    if let Some(ok) = verify_piecewise_abs(ctx, op, left, right, var) {
        return Some(ok);
    }
    if let Some(ok) = exact_trans::verify_log_rationalized(ctx, op, left, right, var) {
        return Some(ok);
    }
    if let Some(ok) = exact_trans::verify_exact_radical(ctx, op, left, right, var) {
        return Some(ok);
    }
    exact_mono::verify_strict_monotone(ctx, op, left, right, var)
}

pub(super) fn cert_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let deg = poly.degree()?;
    if deg == 0 {
        return Some(Vec::new());
    }
    let count = sturm::real_root_count(poly).ok()?;
    if count == 0 {
        return Some(Vec::new());
    }
    let roots = interval_roots::roots_of(poly)?;
    let sorted = interval_roots::sorted_critical(roots)?;
    (sorted.len() == count).then_some(sorted)
}

pub(super) fn rat_poly_of(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    rational_eval::univariate_fraction(expr, &Expr::int(0), var)
}

pub(super) fn poly_pow_tcb(p: &UniPoly, exp: u32) -> Option<UniPoly> {
    if exp == 0 {
        return Some(UniPoly::one());
    }
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(p).ok()?;
    }
    Some(acc)
}

pub(super) fn exact_in_domain(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    pt: &QuadSurd,
) -> bool {
    domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, pt).is_none()
}

fn contains_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0].free_symbols().contains(var) => true,
        _ => expr.any_child(|c| contains_abs(c, var)),
    }
}

fn contains_only_poly_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|c| contains_only_poly_abs(c, var)),
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e)
                .is_some_and(|r| r.is_integer() && r.numer().to_i64().is_some_and(|k| k.abs() <= 4))
                && contains_only_poly_abs(b, var)
        }
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => contains_only_poly_abs(&a[0], var),
        _ => false,
    }
}

fn collect_innermost_abs(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
        && !contains_abs(&a[0], var)
    {
        if !out.contains(&a[0]) {
            out.push(a[0].clone());
        }
        return;
    }
    let _ = expr.any_child(|c| {
        collect_innermost_abs(c, var, out);
        false
    });
}

fn replace_abs_with(expr: &Expr, target: &Expr, neg: bool) -> Expr {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && &a[0] == target
    {
        return if neg {
            Expr::mul(vec![Expr::int(-1), target.clone()])
        } else {
            target.clone()
        };
    }
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| replace_abs_with(c, target, neg))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| replace_abs_with(c, target, neg))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            replace_abs_with(b, target, neg),
            replace_abs_with(e, target, neg),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| replace_abs_with(c, target, neg))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn verify_piecewise_abs(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<bool> {
    if !contains_abs(ctx.original_problem, var)
        || !contains_only_poly_abs(left, var)
        || !contains_only_poly_abs(right, var)
    {
        return None;
    }
    let mut crits = Vec::new();
    collect_abs_region_crits(left, right, var, 0, &mut crits)?;
    let sorted = interval_roots::sorted_critical(crits)?;
    let residual = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let expected = build_surd_intervals(&sorted, |pt| {
        if !exact_in_domain(ctx, var, pt) {
            return Some(false);
        }
        let val = exact_eval::eval_at_point(&residual, var, pt)?;
        Some(rel_holds_ord(op, val.sign_real().ok()?))
    })?;
    Some(match_surd_answer(ctx.answer?, op, var, &expected))
}

fn collect_abs_region_crits(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
    out: &mut Vec<QuadSurd>,
) -> Option<()> {
    if depth > 4 || out.len() > 48 {
        return None;
    }
    let mut inner = Vec::new();
    collect_innermost_abs(left, var, &mut inner);
    collect_innermost_abs(right, var, &mut inner);
    if inner.is_empty() {
        let (num, den) = rational_eval::univariate_fraction(left, right, var)?;
        out.extend(cert_roots(&num)?);
        out.extend(cert_roots(&den)?);
        return Some(());
    }
    if inner.len() > 4 {
        return None;
    }
    let mut bps = Vec::new();
    for a in &inner {
        let (num, den) = rational_eval::univariate_fraction(a, &Expr::int(0), var)?;
        bps.extend(cert_roots(&num)?);
        bps.extend(cert_roots(&den)?);
    }
    let bps = interval_roots::sorted_critical(bps)?;
    out.extend(bps.iter().cloned());
    for s in interval_scan::cell_samples(&bps)? {
        let (mut l2, mut r2) = (left.clone(), right.clone());
        for a in &inner {
            let neg = exact_eval::eval_at_point(a, var, &s)?.sign_real().ok()? == Ordering::Less;
            l2 = replace_abs_with(&l2, a, neg);
            r2 = replace_abs_with(&r2, a, neg);
        }
        collect_abs_region_crits(&l2, &r2, var, depth + 1, out)?;
    }
    Some(())
}

pub(super) fn build_surd_intervals<F>(crits: &[QuadSurd], mut check: F) -> Option<Vec<Interval>>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let samples = interval_scan::cell_samples(crits)?;
    let cell_ok: Vec<bool> = samples.iter().map(&mut check).collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = crits.iter().map(&mut check).collect::<Option<_>>()?;
    let mut raw = Vec::new();
    let mut open: Option<(Option<usize>, bool)> = None;
    for i in 0..cell_ok.len() {
        if cell_ok[i] && open.is_none() {
            open = Some(if i == 0 {
                (None, false)
            } else {
                (Some(i - 1), pt_ok[i - 1])
            });
        }
        if i < crits.len() {
            match (open.take(), cell_ok[i + 1], pt_ok[i]) {
                (Some(s), true, true) => open = Some(s),
                (Some((lo, lc)), true, false) => {
                    raw.push((lo, lc, Some(i), false));
                    open = Some((Some(i), false));
                }
                (Some((lo, lc)), false, ok) => raw.push((lo, lc, Some(i), ok)),
                (None, false, true) => raw.push((Some(i), true, Some(i), true)),
                (None, true, ok) => open = Some((Some(i), ok)),
                (None, false, false) => {}
            }
        } else if let Some((lo, lc)) = open.take() {
            raw.push((lo, lc, None, false));
        }
    }
    raw.into_iter()
        .map(|(lo, lc, hi, hc)| {
            Interval::new(
                make_surd_bound(crits, lo, lc, Bound::neg_inf),
                make_surd_bound(crits, hi, hc, Bound::pos_inf),
            )
            .ok()
        })
        .collect()
}

fn make_surd_bound(
    crits: &[QuadSurd],
    idx: Option<usize>,
    closed: bool,
    inf: fn() -> Bound,
) -> Bound {
    match idx {
        None => inf(),
        Some(k) if closed => Bound::closed(crits[k].to_expr()),
        Some(k) => Bound::open(crits[k].to_expr()),
    }
}

pub(super) fn match_surd_answer(
    ans: &Answer,
    op: RelOp,
    var: &SymbolId,
    expected: &[Interval],
) -> bool {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => expected.is_empty(),
        Answer::IntervalSet {
            var: v,
            intervals: got,
        } if v == var && got.len() == expected.len() => got.iter().zip(expected).all(|(a, b)| {
            bound_eq_exact(a.lower(), b.lower()) && bound_eq_exact(a.upper(), b.upper())
        }),
        Answer::RootSet { roots, .. } if op == RelOp::Eq => match_surd_roots(roots, expected),
        _ => false,
    }
}

fn match_surd_roots(roots: &[crate::ast::Root], expected: &[Interval]) -> bool {
    let Some(exp_pts) = expected
        .iter()
        .map(|iv| match (iv.lower().endpoint(), iv.upper().endpoint()) {
            (Endpoint::Finite(l), Endpoint::Finite(u))
                if iv.lower().is_inclusive() && iv.upper().is_inclusive() && l == u =>
            {
                exact_eval::constant_expr_value(l)
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let Some(got_pts) = roots
        .iter()
        .map(|r| exact_eval::constant_expr_value(&r.expr))
        .collect::<Option<Vec<_>>>()
        .and_then(interval_roots::sorted_critical)
    else {
        return false;
    };
    got_pts.len() == roots.len() && got_pts == exp_pts
}

fn bound_eq_exact(a: &Bound, b: &Bound) -> bool {
    a.is_inclusive() == b.is_inclusive()
        && cmp_endpoint(a.endpoint(), b.endpoint(), &Condition::empty()) == Some(Ordering::Equal)
}
