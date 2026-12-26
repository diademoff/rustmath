//! Independent TCB verifiers for polynomial, rational, piecewise-`abs`, and
//! discrete-`N` 1-variable optimization.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots, rational_eval, sturm, trig_v43_interval_verify};
use super::parse::{OptBounds, OptDomain, UnivarOpt};
use super::parse_mv::{eval_matches, exact_pos_int, point_in_opt_bounds, rat_to_expr};
use super::sturm_cert::{
    build_piece_intervals, rational_bound_surd_on, rational_bounds, rational_eq_count,
    sample_in_open,
};

const MAX_NAT_WINDOW: i64 = 64;

/// Verifies a 1-variable polynomial or rational optimization problem.
pub(super) fn verify_rational_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let Some(surd) = exact_eval::constant_expr_value(val) else {
        return false;
    };
    let Some((lo, hi)) = rational_bounds(bounds) else {
        return false;
    };
    let Some((numer, denom)) =
        rational_eval::univariate_fraction(&opt.obj, &Expr::int(0), &opt.var)
    else {
        return false;
    };
    if !rational_bound_surd_on(
        &numer,
        &denom,
        &surd,
        opt.kind.is_min(),
        lo.as_ref(),
        hi.as_ref(),
    ) {
        return false;
    }
    if let Some(pts) = arg_pts {
        return verify_arg_completeness(opt, val, pts, &numer, &denom, &surd, bounds);
    }
    true
}

fn verify_arg_completeness(
    opt: &UnivarOpt,
    val: &Expr,
    pts: &[Expr],
    numer: &UniPoly,
    denom: &UniPoly,
    surd: &QuadSurd,
    bounds: &OptBounds,
) -> bool {
    if pts.is_empty() {
        return false;
    }
    for (i, p) in pts.iter().enumerate() {
        if point_in_opt_bounds(p, bounds) != Some(true)
            || !eval_matches(&opt.obj, &opt.var, p, val)
            || pts[i + 1..]
                .iter()
                .any(|o| trig_v43_interval_verify::const_eq(p, o))
        {
            return false;
        }
    }
    rational_eq_count(numer, denom, surd, bounds) == Some(pts.len())
}

/// Verifies piecewise-`abs` polynomial/rational 1-variable optimization.
pub(super) fn verify_piecewise_abs_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    if verify_outer_abs(opt, val, bounds, arg_pts) {
        return true;
    }
    verify_split_abs(opt, val, bounds, arg_pts)
}

/// Fast exact check for `±|g(x)|` without factoring or finding roots of `g(x)`.
fn verify_outer_abs(
    opt: &UnivarOpt,
    val: &Expr,
    bounds: &OptBounds,
    arg_pts: Option<&[Expr]>,
) -> bool {
    if arg_pts.is_some() {
        return false;
    }
    let Some((neg_outer, inner)) = peel_signed_abs(&opt.obj) else {
        return false;
    };
    let Some(surd) = exact_eval::constant_expr_value(val) else {
        return false;
    };
    let Some((lo, hi)) = rational_bounds(bounds) else {
        return false;
    };
    let Some((n, d)) = rational_eval::univariate_fraction(inner, &Expr::int(0), &opt.var) else {
        return false;
    };
    let Ok(neg_n) = n.checked_neg() else {
        return false;
    };
    let want_upper_abs = (neg_outer && opt.kind.is_min()) || (!neg_outer && !opt.kind.is_min());
    if !want_upper_abs {
        return false;
    }
    let abs_bound = if neg_outer {
        let Ok(m) = QuadSurd::from_rat(&Rat::zero()).checked_sub(&surd) else {
            return false;
        };
        m
    } else {
        surd
    };
    if abs_bound.sign_real().ok() == Some(Ordering::Less) {
        return false;
    }
    rational_bound_surd_on(&n, &d, &abs_bound, false, lo.as_ref(), hi.as_ref())
        && rational_bound_surd_on(&neg_n, &d, &abs_bound, false, lo.as_ref(), hi.as_ref())
}

fn peel_signed_abs(expr: &Expr) -> Option<(bool, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => Some((false, &a[0])),
        Expr::Mul(xs) => match xs.as_slice() {
            [Expr::Int(k), Expr::Func(FuncKind::Abs, a)]
            | [Expr::Func(FuncKind::Abs, a), Expr::Int(k)]
                if k.to_i64() == Some(-1) && a.len() == 1 =>
            {
                Some((true, &a[0]))
            }
            _ => None,
        },
        _ => None,
    }
}

fn verify_split_abs(
    opt: &UnivarOpt,
    val: &Expr,
    bounds: &OptBounds,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let (Some(surd), Some((lo, hi))) = (
        exact_eval::constant_expr_value(val),
        rational_bounds(bounds),
    ) else {
        return false;
    };
    let mut abs_inners = Vec::new();
    collect_abs_inners(&opt.obj, &opt.var, &mut abs_inners);
    if abs_inners.is_empty() || abs_inners.len() > 6 {
        return false;
    }
    let Some(breaks) = collect_abs_breakpoints(&abs_inners, &opt.var, lo.as_ref(), hi.as_ref())
    else {
        return false;
    };
    let mut total_eq_roots = 0usize;
    for (p_lo, p_hi) in &build_piece_intervals(&lo, &hi, &breaks) {
        let Some(c) = check_abs_piece(opt, &surd, p_lo, p_hi, arg_pts.is_some()) else {
            return false;
        };
        total_eq_roots += c;
    }
    arg_pts
        .is_none_or(|pts| check_piecewise_arg_pts(opt, val, pts, bounds, &breaks, total_eq_roots))
}

fn check_abs_piece(
    opt: &UnivarOpt,
    surd: &QuadSurd,
    p_lo: &Option<Rat>,
    p_hi: &Option<Rat>,
    count_eq: bool,
) -> Option<usize> {
    let sample = sample_in_open(p_lo.as_ref(), p_hi.as_ref())?;
    let branch = resolve_abs_on_piece(&opt.obj, &opt.var, &sample)?;
    let (n, d) = rational_eval::univariate_fraction(&branch, &Expr::int(0), &opt.var)?;
    if !rational_bound_surd_on(
        &n,
        &d,
        surd,
        opt.kind.is_min(),
        p_lo.as_ref(),
        p_hi.as_ref(),
    ) {
        return None;
    }
    if !count_eq {
        return Some(0);
    }
    let sub_bounds = OptBounds {
        lo: p_lo.as_ref().map(|r| (rat_to_expr(r), false)),
        hi: p_hi.as_ref().map(|r| (rat_to_expr(r), false)),
    };
    rational_eq_count(&n, &d, surd, &sub_bounds)
}

fn check_piecewise_arg_pts(
    opt: &UnivarOpt,
    val: &Expr,
    pts: &[Expr],
    bounds: &OptBounds,
    breaks: &[Rat],
    open_count: usize,
) -> bool {
    let mut total = open_count;
    let mut boundary_pts = breaks.iter().map(rat_to_expr).collect::<Vec<_>>();
    if let Some((e, true)) = &bounds.lo {
        boundary_pts.push(e.clone());
    }
    if let Some((e, true)) = &bounds.hi {
        boundary_pts.push(e.clone());
    }
    for bp in &boundary_pts {
        if eval_matches(&opt.obj, &opt.var, bp, val) {
            total += 1;
        }
    }
    !pts.is_empty()
        && pts.len() == total
        && pts.iter().enumerate().all(|(i, p)| {
            point_in_opt_bounds(p, bounds) == Some(true)
                && eval_matches(&opt.obj, &opt.var, p, val)
                && !pts[i + 1..]
                    .iter()
                    .any(|o| trig_v43_interval_verify::const_eq(p, o))
        })
}

fn collect_abs_inners(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [inner] = args.as_slice()
        && inner.free_symbols().contains(var)
    {
        out.push(inner.clone());
    }
    let _ = expr.any_child(|c| {
        collect_abs_inners(c, var, out);
        false
    });
}

fn collect_abs_breakpoints(
    inners: &[Expr],
    var: &SymbolId,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
) -> Option<Vec<Rat>> {
    let mut pts = Vec::new();
    for inner in inners {
        let (n, d) = rational_eval::univariate_fraction(inner, &Expr::int(0), var)?;
        for poly in [&n, &d] {
            if poly.degree().is_none_or(|deg| deg == 0) {
                continue;
            }
            let roots = interval_roots::roots_of(poly)?;
            if sturm::real_root_count(poly).ok() != Some(roots.len()) {
                return None;
            }
            for rt in roots {
                if !rt.b().is_zero() {
                    return None;
                }
                let r = rt.a().clone();
                if lo.is_none_or(|a| &r > a) && hi.is_none_or(|b| &r < b) {
                    pts.push(r);
                }
            }
        }
    }
    pts.sort();
    pts.dedup();
    Some(pts)
}

fn resolve_abs_on_piece(expr: &Expr, var: &SymbolId, sample: &Rat) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = resolve_abs_on_piece(&args[0], var, sample)?;
            let val = exact_eval::eval_at_point(&inner, var, &QuadSurd::from_rat(sample))?;
            let sign = val.sign_real().ok()?;
            if sign == Ordering::Equal {
                return None;
            }
            Some(if sign == Ordering::Less {
                Expr::mul(vec![Expr::int(-1), inner])
            } else {
                inner
            })
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|e| resolve_abs_on_piece(e, var, sample))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|e| resolve_abs_on_piece(e, var, sample))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            resolve_abs_on_piece(b, var, sample)?,
            resolve_abs_on_piece(e, var, sample)?,
        )),
        Expr::Func(k, xs) => xs
            .iter()
            .map(|e| resolve_abs_on_piece(e, var, sample))
            .collect::<Option<Vec<_>>>()
            .map(|v| Expr::func(*k, v)),
        other => Some(other.clone()),
    }
}

/// Verifies discrete `n in N` (`n >= 1`) optimization for rational sequences.
pub(super) fn verify_discrete_nat_opt(opt: &UnivarOpt, val: &Expr, witness: &Expr) -> bool {
    if opt.domain != OptDomain::Nat {
        return false;
    }
    if exact_pos_int(witness).is_none() || !eval_matches(&opt.obj, &opt.var, witness, val) {
        return false;
    }
    let Some(v_rat) = exact_eval::constant_rational(val) else {
        return false;
    };
    let Some((numer, denom)) =
        rational_eval::univariate_fraction(&opt.obj, &Expr::int(0), &opt.var)
    else {
        return false;
    };
    let v_surd = QuadSurd::from_rat(&v_rat);
    let mut cutoff = None;
    for m in 1..=MAX_NAT_WINDOW {
        let m_rat = Rat::from_i64(m);
        if rational_bound_surd_on(
            &numer,
            &denom,
            &v_surd,
            opt.kind.is_min(),
            Some(&m_rat),
            None,
        ) {
            cutoff = Some(m);
            break;
        }
    }
    let Some(m_cut) = cutoff else {
        return false;
    };
    for n in 1..=m_cut {
        let nr = Rat::from_i64(n);
        let (Ok(nv), Ok(dv)) = (numer.eval_rat(&nr), denom.eval_rat(&nr)) else {
            return false;
        };
        if dv.is_zero() {
            return false;
        }
        let Ok(fv) = nv.checked_div(&dv) else {
            return false;
        };
        if (opt.kind.is_min() && fv < v_rat) || (!opt.kind.is_min() && fv > v_rat) {
            return false;
        }
    }
    true
}
