//! Finite-domain bounding-box extraction and bounded mixed/composite-argument
//! 1-variable trigonometric equation solver.

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Constraint, Expr, FuncKind, RelOp, Solution, SymbolId};
use crate::canon::{canon, canon_expand};

use super::common::{
    EVAL_TOL, Family, diff_expr, flatten_mul, fold_trig_consts, period_expr, period_f64, prod_expr,
};
use super::comp::{try_inv_trig_of_trig, try_trig_of_sqrt_poly};
use super::eval::{
    build_no_sol, build_roots_sol, eval_f64_const, eval_f64_var, guards_hold_f64, intrinsic_domain,
};
use super::ms_poly::solve_ms_poly;
use super::poly::solve_periodic_eq;
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};

/// A finite real bounding box `[lo, hi]` derived from domain guards or inequalities.
#[derive(Clone, Debug)]
pub(super) struct FiniteBox {
    pub(super) lo: f64,
    pub(super) hi: f64,
    pub(super) lo_expr: Expr,
    pub(super) hi_expr: Expr,
    pub(super) lo_closed: bool,
    pub(super) hi_closed: bool,
}

/// Extracts a finite bounding box `[lo, hi]` from intrinsic domain guards of `expr`.
pub(super) fn extract_finite_box(expr: &Expr, var: &SymbolId) -> Option<FiniteBox> {
    let dom = intrinsic_domain(expr);
    let mut lo: Option<(f64, Expr, bool)> = None;
    let mut hi: Option<(f64, Expr, bool)> = None;
    for g in &dom.constraints {
        let (target, strict) = match g {
            Constraint::NonNegative(e) => (e, false),
            Constraint::Positive(e) => (e, true),
            _ => continue,
        };
        if let Some((b_lo, b_hi)) = poly_nonneg_bounds(target, var, strict) {
            tighten_lo(&mut lo, b_lo);
            tighten_hi(&mut hi, b_hi);
        }
    }
    let ((lv, le, lc), (hv, he, hc)) = (lo?, hi?);
    (lv <= hv + 1e-9 && hv - lv <= 200.0).then_some(FiniteBox {
        lo: lv,
        hi: hv,
        lo_expr: le,
        hi_expr: he,
        lo_closed: lc,
        hi_closed: hc,
    })
}

fn tighten_lo(cur: &mut Option<(f64, Expr, bool)>, cand: Option<(f64, Expr, bool)>) {
    let Some(c) = cand else { return };
    match cur {
        None => *cur = Some(c),
        Some(prev) if c.0 > prev.0 + 1e-11 => *cur = Some(c),
        Some(prev) if (c.0 - prev.0).abs() <= 1e-11 && !c.2 => prev.2 = false,
        _ => {}
    }
}

fn tighten_hi(cur: &mut Option<(f64, Expr, bool)>, cand: Option<(f64, Expr, bool)>) {
    let Some(c) = cand else { return };
    match cur {
        None => *cur = Some(c),
        Some(prev) if c.0 < prev.0 - 1e-11 => *cur = Some(c),
        Some(prev) if (c.0 - prev.0).abs() <= 1e-11 && !c.2 => prev.2 = false,
        _ => {}
    }
}

/// Solves `P(var) >= 0` (or `> 0`) for linear or downward-opening quadratic `P` to `(lo, hi)`.
#[allow(clippy::type_complexity)]
pub(super) fn poly_nonneg_bounds(
    expr: &Expr,
    var: &SymbolId,
    strict: bool,
) -> Option<(Option<(f64, Expr, bool)>, Option<(f64, Expr, bool)>)> {
    if !expr.free_symbols().contains(var) {
        return None;
    }
    let expanded = canon_expand(&fold_trig_consts(expr)).ok()?;
    let poly = extract_var_ms_poly(&expanded, var)?;
    let deg = *poly.keys().next_back()?;
    let closed = !strict;
    if deg == 1 {
        let a = super::ms::ms_to_f64(poly.get(&1)?)?;
        let r = solve_ms_poly(&poly)?.into_iter().next()?;
        let rv = eval_f64_const(&r)?;
        return Some(if a > 0.0 {
            (Some((rv, r, closed)), None)
        } else {
            (None, Some((rv, r, closed)))
        });
    }
    if deg == 2 {
        let a = super::ms::ms_to_f64(poly.get(&2)?)?;
        if a >= 0.0 {
            return None;
        }
        let mut rs: Vec<(f64, Expr)> = solve_ms_poly(&poly)?
            .into_iter()
            .filter_map(|e| Some((eval_f64_const(&e)?, e)))
            .collect();
        if rs.is_empty() {
            return Some((
                Some((1.0, Expr::int(1), false)),
                Some((-1.0, Expr::int(-1), false)),
            ));
        }
        rs.sort_by(|x, y| x.0.total_cmp(&y.0));
        let lo = rs[0].clone();
        let hi = rs.last()?.clone();
        return Some((Some((lo.0, lo.1, closed)), Some((hi.0, hi.1, closed))));
    }
    None
}

/// Enumerates every exact root of periodic families `fams` falling inside `[lo, hi]`.
pub(super) fn enumerate_fams_in_box(fams: &[Family], fbox: &FiniteBox) -> Option<Vec<Expr>> {
    let mut out: Vec<(f64, Expr)> = Vec::new();
    for f in fams {
        let bf = eval_f64_const(&f.base)?;
        let pf = period_f64(&f.period)?;
        if pf <= 1e-9 {
            return None;
        }
        let k_min = ((fbox.lo - bf) / pf).floor() as i64 - 1;
        let k_max = ((fbox.hi - bf) / pf).ceil() as i64 + 1;
        if k_max - k_min > 80 {
            return None;
        }
        for k in k_min..=k_max {
            let x = bf + (k as f64) * pf;
            let in_lo = if fbox.lo_closed {
                x >= fbox.lo - 1e-8
            } else {
                x > fbox.lo + 1e-8
            };
            let in_hi = if fbox.hi_closed {
                x <= fbox.hi + 1e-8
            } else {
                x < fbox.hi - 1e-8
            };
            if !in_lo || !in_hi {
                continue;
            }
            let e = if k == 0 {
                f.base.clone()
            } else {
                canon(&Expr::add(vec![
                    f.base.clone(),
                    Expr::mul(vec![Expr::int(k), period_expr(&f.period)]),
                ]))
                .ok()?
            };
            if !out.iter().any(|(v, _)| (v - x).abs() < 1e-6) {
                out.push((x, e));
            }
        }
    }
    out.sort_by(|a, b| a.0.total_cmp(&b.0));
    Some(out.into_iter().map(|(_, e)| e).collect())
}

/// Solves finite-domain mixed and composite-argument 1-variable trig equations.
pub(super) fn try_solve_finite_eq(input: &Expr, var: &SymbolId) -> Option<Solution> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return None;
    };
    let (fl, fr) = (fold_trig_consts(left), fold_trig_consts(right));
    let fbox = extract_finite_box(input, var)?;
    if fbox.lo > fbox.hi + 1e-9 {
        return Some(build_no_sol(
            input,
            var,
            "trig_bounded_contradiction",
            Confidence::Proved,
        ));
    }
    let cands = try_factored_finite(&fl, &fr, var, &fbox)
        .or_else(|| try_same_base_log_finite(&fl, &fr, var, &fbox))
        .or_else(|| try_trig_of_sqrt_poly(&fl, &fr, var, &fbox))
        .or_else(|| try_inv_trig_of_trig(&fl, &fr, var, &fbox))?;
    let dom = intrinsic_domain(input);
    let mut kept = Vec::new();
    for c in cands {
        let Some(x) = eval_f64_const(&c) else {
            continue;
        };
        if !guards_hold_f64(&dom.constraints, var, x) {
            continue;
        }
        let (Some(lv), Some(rv)) = (eval_f64_var(&fl, var, x), eval_f64_var(&fr, var, x)) else {
            continue;
        };
        if (lv - rv).abs() <= EVAL_TOL * (1.0 + lv.abs().max(rv.abs()))
            && !kept
                .iter()
                .any(|e| eval_f64_const(e).is_some_and(|v| (v - x).abs() < 1e-6))
        {
            kept.push(c);
        }
    }
    Some(build_roots_sol(
        input,
        var,
        kept,
        "trig_v43_bounded_mixed",
        Confidence::Numeric,
    ))
}

/// Handles `F_1(x) * F_2(x) * ... = 0` or `A * G(x) = B * G(x)` on a finite box.
fn try_factored_finite(
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    fbox: &FiniteBox,
) -> Option<Vec<Expr>> {
    let target = if *fr == Expr::int(0) {
        fl.clone()
    } else if *fl == Expr::int(0) {
        fr.clone()
    } else {
        factor_common_expr(fl, fr)?
    };
    let mut facs = Vec::new();
    flatten_mul(&target, &mut facs);
    if facs.len() < 2 {
        return None;
    }
    let mut out = Vec::new();
    for f in facs {
        if !f.free_symbols().contains(var) {
            continue;
        }
        if let Expr::Pow(_b, e) = &f
            && matches!(e.as_ref(), Expr::Int(v) if v.is_negative())
        {
            continue;
        }
        let inner = match &f {
            Expr::Func(FuncKind::Sqrt | FuncKind::Abs, a) if a.len() == 1 => a[0].clone(),
            Expr::Pow(b, e) if matches!(e.as_ref(), Expr::Int(v) if v.is_positive()) => {
                b.as_ref().clone()
            }
            other => other.clone(),
        };
        if let Some(fams) =
            solve_periodic_eq(&Expr::rel(RelOp::Eq, inner.clone(), Expr::int(0)), var)
        {
            out.extend(enumerate_fams_in_box(&fams, fbox)?);
        } else if let Some(roots) =
            solve_ms_poly(&extract_var_ms_poly(&clear_neg_pow_in(&inner, var)?, var)?)
        {
            out.extend(roots);
        } else {
            out.extend(try_log_zero_finite(&inner, var, fbox)?);
        }
    }
    Some(out)
}

fn factor_common_expr(fl: &Expr, fr: &Expr) -> Option<Expr> {
    let (mut lf, mut rf) = (Vec::new(), Vec::new());
    flatten_mul(fl, &mut lf);
    flatten_mul(fr, &mut rf);
    if let Some(common) = lf.iter().find(|f| rf.contains(f)).cloned() {
        let l_rem: Vec<Expr> = lf.into_iter().filter(|f| *f != common).collect();
        let r_rem: Vec<Expr> = rf.into_iter().filter(|f| *f != common).collect();
        return Some(Expr::mul(vec![
            common,
            diff_expr(&prod_expr(l_rem), &prod_expr(r_rem)),
        ]));
    }
    factor_trig_sq_side(fl, fr).or_else(|| factor_trig_sq_side(fr, fl))
}

/// Factors `trig^2(u) * A = B` when `B` reduces identically to `c * trig^2(u)`.
fn factor_trig_sq_side(prod_side: &Expr, other_side: &Expr) -> Option<Expr> {
    let mut facs = Vec::new();
    flatten_mul(prod_side, &mut facs);
    for (idx, f) in facs.iter().enumerate() {
        let Expr::Pow(b, p) = f else { continue };
        if !matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) {
            continue;
        }
        let Expr::Func(FuncKind::Sin | FuncKind::Cos, a) = b.as_ref() else {
            continue;
        };
        if a.len() != 1 || a[0].free_symbols().len() != 1 {
            continue;
        }
        let var = a[0].free_symbols().into_iter().next()?;
        let lin_o = canon_expand(&super::poly::linearize_trig(other_side, &var)).ok()?;
        let lin_f = canon_expand(&super::poly::linearize_trig(f, &var)).ok()?;
        let ratio = exact_lin_ratio(&lin_o, &lin_f, &var)?;
        let rem: Vec<Expr> = facs
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != idx)
            .map(|(_, e)| e.clone())
            .collect();
        return Some(Expr::mul(vec![
            f.clone(),
            canon(&diff_expr(&prod_expr(rem), &ratio)).ok()?,
        ]));
    }
    None
}

fn exact_lin_ratio(num: &Expr, den: &Expr, var: &SymbolId) -> Option<Expr> {
    let (nv, dv) = (eval_f64_var(num, var, 0.37)?, eval_f64_var(den, var, 0.37)?);
    if dv.abs() < 1e-8 {
        return None;
    }
    let rf = nv / dv;
    for d in 1..=12i64 {
        let n = (rf * d as f64).round() as i64;
        if (rf - n as f64 / d as f64).abs() < 1e-8 {
            let cand = if d == 1 {
                Expr::int(n)
            } else {
                Expr::rat(n, d)
            };
            let chk =
                canon_expand(&diff_expr(num, &Expr::mul(vec![cand.clone(), den.clone()]))).ok()?;
            if chk == Expr::int(0) {
                return Some(cand);
            }
        }
    }
    None
}

fn try_log_zero_finite(inner: &Expr, var: &SymbolId, fbox: &FiniteBox) -> Option<Vec<Expr>> {
    let (arg, base, rhs) = match inner {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => (a[0].clone(), a[1].clone(), Expr::int(0)),
        Expr::Add(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Func(FuncKind::Log, a), c) | (c, Expr::Func(FuncKind::Log, a))
                if a.len() == 2 && !c.free_symbols().contains(var) =>
            {
                (
                    a[0].clone(),
                    a[1].clone(),
                    Expr::mul(vec![Expr::int(-1), c.clone()]),
                )
            }
            _ => return None,
        },
        _ => return None,
    };
    let target = canon(&Expr::pow(base, rhs)).ok()?;
    let eq = Expr::rel(RelOp::Eq, arg.clone(), target.clone());
    if let Some(fams) = solve_periodic_eq(&eq, var) {
        return enumerate_fams_in_box(&fams, fbox);
    }
    let cleared = clear_neg_pow_in(&diff_expr(&arg, &target), var)?;
    solve_ms_poly(&extract_var_ms_poly(&cleared, var)?)
}

/// Handles `log_b(A) = log_b(B)` or `a^(F(x)) = a^(G(x))` on a finite domain.
fn try_same_base_log_finite(
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    fbox: &FiniteBox,
) -> Option<Vec<Expr>> {
    let eq = match (fl, fr) {
        (Expr::Func(FuncKind::Log, la), Expr::Func(FuncKind::Log, ra))
            if la.len() == 2 && ra.len() == 2 && la[1] == ra[1] =>
        {
            Expr::rel(RelOp::Eq, la[0].clone(), ra[0].clone())
        }
        (Expr::Func(FuncKind::Log, la), other)
            if la.len() == 2 && !other.free_symbols().contains(var) =>
        {
            Expr::rel(
                RelOp::Eq,
                la[0].clone(),
                canon(&Expr::pow(la[1].clone(), other.clone())).ok()?,
            )
        }
        (Expr::Pow(b1, e1), Expr::Pow(b2, e2)) if b1 == b2 && !b1.free_symbols().contains(var) => {
            Expr::rel(RelOp::Eq, e1.as_ref().clone(), e2.as_ref().clone())
        }
        _ => return None,
    };
    if let Some(fams) = solve_periodic_eq(&eq, var) {
        return enumerate_fams_in_box(&fams, fbox);
    }
    let Expr::Rel(RelOp::Eq, a, b) = eq else {
        return None;
    };
    let cleared = clear_neg_pow_in(&diff_expr(&a, &b), var)?;
    solve_ms_poly(&extract_var_ms_poly(&cleared, var)?)
}
