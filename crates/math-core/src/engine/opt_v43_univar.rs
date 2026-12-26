//! 1-variable optimization solvers: polynomial, rational, piecewise-`abs`, and discrete-`N`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;
use crate::verify::eval_at_point;

use super::helpers::{
    UnivarSolve, best_of_candidates, eval_clean, eval_poly_rat, poly_roots_in_bounds,
    push_closed_endpoints, rat_to_expr, rational_bounds, rational_roots_open,
};
use super::parse::{OptBounds, OptDomain, UnivarOpt};
use super::trans::solve_univar_trans;
use super::trig::solve_univar_trig;

const MAX_NAT_SCAN: i64 = 64;

/// Dispatches all 1-variable optimization solvers in deterministic order.
pub(super) fn solve_univar(opt: &UnivarOpt) -> Option<UnivarSolve> {
    if opt.domain == OptDomain::Nat {
        return solve_discrete_nat(opt);
    }
    if opt.domain == OptDomain::RealExclPoles {
        return solve_univar_trig(opt);
    }
    solve_rational_opt(opt)
        .or_else(|| solve_piecewise_abs(opt))
        .or_else(|| solve_univar_trig(opt))
        .or_else(|| solve_univar_trans(opt))
}

/// Solves 1-variable polynomial or rational optimization via exact derivative roots + endpoints.
pub(super) fn solve_rational_opt(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let form = extract_rational(&opt.obj, &opt.var).ok()??;
    let crit_poly = deriv_numerator(&form.numer, &form.denom)?;
    let mut cands = poly_roots_in_bounds(&crit_poly, bounds)?;
    push_closed_endpoints(bounds, &mut cands);
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &cands)
}

/// Computes `numer' * denom - numer * denom'`.
pub(super) fn deriv_numerator(numer: &UniPoly, denom: &UniPoly) -> Option<UniPoly> {
    let dn = numer.derivative().ok()?;
    let dd = denom.derivative().ok()?;
    let t1 = dn.checked_mul(denom).ok()?;
    let t2 = numer.checked_mul(&dd).ok()?;
    t1.checked_sub(&t2).ok()
}

/// Solves piecewise-`abs` rational optimization (outer `±|g|` fast path + breakpoint split).
fn solve_piecewise_abs(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    if let Some(res) = solve_outer_abs(opt, bounds) {
        return Some(res);
    }
    solve_split_abs(opt, bounds)
}

/// Fast path for `min(-|g|)` and `max(|g|)` where `g` is rational (avoids factoring `g = 0`).
fn solve_outer_abs(opt: &UnivarOpt, bounds: &OptBounds) -> Option<UnivarSolve> {
    if opt.kind.is_arg() {
        return None;
    }
    let (neg_outer, inner) = peel_signed_abs(&opt.obj)?;
    let want_upper_abs = (neg_outer && opt.kind.is_min()) || (!neg_outer && !opt.kind.is_min());
    if !want_upper_abs {
        return None;
    }
    let form = extract_rational(inner, &opt.var).ok()??;
    let crit_poly = deriv_numerator(&form.numer, &form.denom)?;
    let mut cands = poly_roots_in_bounds(&crit_poly, bounds)?;
    push_closed_endpoints(bounds, &mut cands);
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &cands)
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

fn solve_split_abs(opt: &UnivarOpt, bounds: &OptBounds) -> Option<UnivarSolve> {
    let (lo, hi) = rational_bounds(bounds)?;
    let mut inners = Vec::new();
    collect_abs_inners(&opt.obj, &opt.var, &mut inners);
    if inners.is_empty() || inners.len() > 6 {
        return None;
    }
    let breaks = collect_abs_breakpoints(&inners, &opt.var, lo.as_ref(), hi.as_ref())?;
    let pieces = build_piece_intervals(&lo, &hi, &breaks);
    let mut cands: Vec<Expr> = breaks.iter().map(rat_to_expr).collect();
    push_closed_endpoints(bounds, &mut cands);
    for (p_lo, p_hi) in &pieces {
        let sample = sample_in_open(p_lo.as_ref(), p_hi.as_ref())?;
        let branch = resolve_abs_on_piece(&opt.obj, &opt.var, &sample)?;
        let form = extract_rational(&branch, &opt.var).ok()??;
        let crit_poly = deriv_numerator(&form.numer, &form.denom)?;
        let sub_bounds = OptBounds {
            lo: p_lo.as_ref().map(|r| (rat_to_expr(r), false)),
            hi: p_hi.as_ref().map(|r| (rat_to_expr(r), false)),
        };
        cands.extend(poly_roots_in_bounds(&crit_poly, &sub_bounds)?);
    }
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &cands)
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
        let form = extract_rational(inner, var).ok()??;
        pts.extend(rational_roots_open(&form.numer, lo, hi)?);
        pts.extend(rational_roots_open(&form.denom, lo, hi)?);
    }
    pts.sort();
    pts.dedup();
    Some(pts)
}

fn build_piece_intervals(
    lo: &Option<Rat>,
    hi: &Option<Rat>,
    breaks: &[Rat],
) -> Vec<(Option<Rat>, Option<Rat>)> {
    let mut out = Vec::with_capacity(breaks.len() + 1);
    let mut cur = lo.clone();
    for b in breaks {
        out.push((cur, Some(b.clone())));
        cur = Some(b.clone());
    }
    out.push((cur, hi.clone()));
    out
}

fn sample_in_open(lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Rat> {
    let two = Rat::from_i64(2);
    match (lo, hi) {
        (Some(a), Some(b)) => (a < b)
            .then(|| a.checked_add(b).ok()?.checked_div(&two).ok())
            .flatten(),
        (Some(a), None) => a.checked_add(&Rat::one()).ok(),
        (None, Some(b)) => b.checked_sub(&Rat::one()).ok(),
        (None, None) => Some(Rat::zero()),
    }
}

fn resolve_abs_on_piece(expr: &Expr, var: &SymbolId, sample: &Rat) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = resolve_abs_on_piece(&args[0], var, sample)?;
            let val = eval_at_point(&inner, var, &QuadSurd::from_rat(sample))?;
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

/// Solves discrete `n in N` (`n >= 1`) optimization for rational sequences.
fn solve_discrete_nat(opt: &UnivarOpt) -> Option<UnivarSolve> {
    if opt.kind.is_arg() {
        return None;
    }
    let form = extract_rational(&opt.obj, &opt.var).ok()??;
    let mut best: Option<(i64, Rat)> = None;
    for n in 1..=MAX_NAT_SCAN {
        let nr = Rat::from_i64(n);
        let (nv, dv) = (
            eval_poly_rat(&form.numer, &nr)?,
            eval_poly_rat(&form.denom, &nr)?,
        );
        if dv.is_zero() {
            return None;
        }
        let fv = nv.checked_div(&dv).ok()?;
        let replace = match &best {
            None => true,
            Some((_, prev)) => {
                if opt.kind.is_min() {
                    fv < *prev
                } else {
                    fv > *prev
                }
            }
        };
        if replace {
            best = Some((n, fv));
        }
    }
    let (n_star, v_star) = best?;
    Some(UnivarSolve {
        val: eval_clean(&rat_to_expr(&v_star)),
        pts: vec![Expr::int(n_star)],
        periodic: None,
    })
}
