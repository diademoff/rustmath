//! Boundedness, Cauchy-Schwarz modulated extrema-lock, sum-of-nonnegatives,
//! and range-separation solvers for 1-variable trigonometric equations.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::common::{
    AngleLin, EVAL_TOL, Family, compute_period, diff_expr, flatten_add, flatten_mul,
    fold_trig_consts, linear_angle,
};
use super::eval::{
    build_no_sol, build_periodic_sol, build_roots_sol, eval_f64_const, eval_f64_var,
    guards_hold_f64, intrinsic_domain,
};
use super::ms::{Ms, ms_add, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_sqrt_quad, ms_to_quad};
use super::ms_poly::{atan2_exact, lift_trig_value, solve_ms_poly};
use super::poly::{same_angle, solve_periodic_eq};
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};
use super::poly_weier::filter_and_dedup;
use super::range::{expr_range_bound, find_abs_zero_point};

pub(super) use super::range::solve_linear_in_var;

/// Tries boundedness / extrema-lock / sum-of-nonnegatives / range-separation routes.
pub(super) fn try_solve_bounded(input: &Expr, var: &SymbolId) -> Option<Solution> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return None;
    };
    let (fl, fr) = (fold_trig_consts(left), fold_trig_consts(right));
    try_range_separation(input, &fl, &fr, var)
        .or_else(|| try_sum_nonneg_zero(input, &fl, &fr, var))
        .or_else(|| try_cauchy_modulated_lock(input, &fl, &fr, var))
        .or_else(|| super::nested::try_multi_group_cauchy_lock(input, &fl, &fr, var))
        .or_else(|| try_bounded_sum_lock(input, &fl, &fr, var))
}

/// Handles `LHS >= c >= RHS` (touching at a unique point or strictly separated -> `NoSolution`).
fn try_range_separation(input: &Expr, fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Solution> {
    let (lb, rb) = (expr_range_bound(fl, var, 0)?, expr_range_bound(fr, var, 0)?);
    if lb.lo > rb.hi + 1e-9 || rb.lo > lb.hi + 1e-9 {
        return Some(build_no_sol(
            input,
            var,
            "trig_bounded_contradiction",
            Confidence::Proved,
        ));
    }
    let c_val = if (lb.lo - rb.hi).abs() < 1e-9 && !lb.lo_strict && !rb.hi_strict {
        lb.lo
    } else if (rb.lo - lb.hi).abs() < 1e-9 && !rb.lo_strict && !lb.hi_strict {
        rb.lo
    } else {
        return None;
    };
    let cand = find_abs_zero_point(fl, var).or_else(|| find_abs_zero_point(fr, var))?;
    let dom = intrinsic_domain(input);
    let x0 = eval_f64_const(&cand)?;
    if guards_hold_f64(&dom.constraints, var, x0)
        && eval_f64_var(fl, var, x0).is_some_and(|v| (v - c_val).abs() <= EVAL_TOL)
        && eval_f64_var(fr, var, x0).is_some_and(|v| (v - c_val).abs() <= EVAL_TOL)
    {
        return Some(build_roots_sol(
            input,
            var,
            vec![cand],
            "trig_bounded_extrema_lock",
            Confidence::Proved,
        ));
    }
    Some(build_no_sol(
        input,
        var,
        "trig_bounded_contradiction",
        Confidence::Proved,
    ))
}

/// Solves `A + B = 0` where all terms share one sign (`>= 0` or `<= 0`).
fn try_sum_nonneg_zero(input: &Expr, fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Solution> {
    let diff = canon_expand(&diff_expr(fl, fr)).ok()?;
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let all_nonneg = terms
        .iter()
        .all(|t| expr_range_bound(t, var, 0).is_some_and(|b| b.lo >= -1e-12));
    let all_nonpos = terms
        .iter()
        .all(|t| expr_range_bound(t, var, 0).is_some_and(|b| b.hi <= 1e-12));
    if !all_nonneg && !all_nonpos {
        return None;
    }
    let (mut periodic_sets, mut finite_sets) = (Vec::new(), Vec::new());
    for t in &terms {
        if let Some(fams) = solve_term_zero(t, var) {
            periodic_sets.push(fams);
        } else {
            finite_sets.push(solve_alg_zero(t, var)?);
        }
    }
    if let Some(first_fin) = finite_sets.into_iter().next() {
        let dom = intrinsic_domain(input);
        let kept =
            super::guarded::filter_finite_roots(input, fl, fr, var, &dom.constraints, first_fin);
        return Some(build_roots_sol(
            input,
            var,
            kept,
            "trig_bounded_extrema_lock",
            Confidence::Numeric,
        ));
    }
    let prob_per = compute_period(input, var)?;
    let kept = filter_and_dedup(input, var, &prob_per, periodic_sets.into_iter().next()?)?;
    Some(build_periodic_sol(
        input,
        var,
        &kept,
        "trig_bounded_extrema_lock",
        Confidence::Numeric,
    ))
}

fn solve_term_zero(t: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let base = match t {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs, a) if a.len() == 1 => &a[0],
        Expr::Pow(b, e) if matches!(e.as_ref(), Expr::Int(v) if v.is_positive()) => b.as_ref(),
        other => other,
    };
    solve_periodic_eq(&Expr::rel(RelOp::Eq, base.clone(), Expr::int(0)), var)
}

fn solve_alg_zero(t: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let base = match t {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs, a) if a.len() == 1 => a[0].clone(),
        Expr::Pow(b, e) if matches!(e.as_ref(), Expr::Int(v) if v.is_positive()) => {
            b.as_ref().clone()
        }
        other => other.clone(),
    };
    solve_ms_poly(&extract_var_ms_poly(&clear_neg_pow_in(&base, var)?, var)?)
}

/// Solves modulated Cauchy-Schwarz locks: `a*sin(u) + b*mod(v)*cos(u) = c`.
fn try_cauchy_modulated_lock(
    input: &Expr,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let diff = canon_expand(&diff_expr(fl, fr)).ok()?;
    let prob_per = compute_period(&diff, var)?;
    let (sa, cb, u_ang, c_val) = parse_cauchy_pair(&diff, var)?;
    let r2 = ms_add(&ms_mul(&sa, &sa)?, &ms_mul(&cb, &cb)?)?;
    let r = ms_sqrt_quad(&ms_to_quad(&r2)?)?;
    let c_abs = if c_val.sign_real().ok()? == Ordering::Less {
        QuadSurd::from_rat(&Rat::zero()).checked_sub(&c_val).ok()?
    } else {
        c_val.clone()
    };
    match c_abs.cmp_real(&r).ok()? {
        Ordering::Greater => {
            return Some(build_no_sol(
                input,
                var,
                "trig_bounded_contradiction",
                Confidence::Proved,
            ));
        }
        Ordering::Less => return None,
        Ordering::Equal => {}
    }
    let fams = lift_cauchy_branches(&sa, &cb, &u_ang, &r, &c_val)?;
    let kept = filter_and_dedup(input, var, &prob_per, fams)?;
    Some(build_periodic_sol(
        input,
        var,
        &kept,
        "trig_bounded_extrema_lock",
        Confidence::Numeric,
    ))
}

fn parse_cauchy_pair(diff: &Expr, var: &SymbolId) -> Option<(Ms, Ms, AngleLin, QuadSurd)> {
    let mut raw = Vec::new();
    flatten_add(diff, &mut raw);
    let (mut c_term, mut mod_terms) = (BTreeMap::new(), Vec::new());
    for item in raw {
        if !item.free_symbols().contains(var) {
            c_term = ms_add(&c_term, &ms_from_expr(&item, 0)?)?;
        } else {
            mod_terms.push(parse_modulated_term(&item, var)?);
        }
    }
    if mod_terms.len() != 2 || c_term.is_empty() {
        return None;
    }
    let (t1, t2) = (&mod_terms[0], &mod_terms[1]);
    if !same_angle(&t1.u_ang, &t2.u_ang) || t1.u_kind == t2.u_kind {
        return None;
    }
    let (sa, cb) = if t1.u_kind == FuncKind::Sin {
        (t1.coeff.clone(), t2.coeff.clone())
    } else {
        (t2.coeff.clone(), t1.coeff.clone())
    };
    Some((sa, cb, t1.u_ang.clone(), ms_to_quad(&ms_neg(&c_term))?))
}

fn lift_cauchy_branches(
    sa: &Ms,
    cb: &Ms,
    u_ang: &AngleLin,
    r: &QuadSurd,
    c_val: &QuadSurd,
) -> Option<Vec<Family>> {
    let target = c_val.checked_div(r).ok()?.to_expr();
    let sa_n = ms_to_quad(sa)?.checked_div(r).ok()?;
    let mut fams = Vec::new();
    for sgn in [1i64, -1i64] {
        let b_eff = if sgn > 0 {
            ms_to_quad(cb)?
        } else {
            ms_to_quad(&ms_neg(cb))?
        };
        let phi = atan2_exact(&b_eff.checked_div(r).ok()?, &sa_n)?;
        let shifted = AngleLin {
            slope: u_ang.slope.clone(),
            shift: canon(&Expr::add(vec![u_ang.shift.clone(), phi])).ok()?,
        };
        fams.extend(lift_trig_value(FuncKind::Sin, &target, &shifted)?);
    }
    Some(fams)
}

struct ModTerm {
    coeff: Ms,
    u_kind: FuncKind,
    u_ang: AngleLin,
}

fn parse_modulated_term(item: &Expr, var: &SymbolId) -> Option<ModTerm> {
    let mut facs = Vec::new();
    flatten_mul(item, &mut facs);
    let (mut coeff, mut trigs) = (ms_i64(1), Vec::new());
    for f in facs {
        if !f.free_symbols().contains(var) {
            coeff = ms_mul(&coeff, &ms_from_expr(&f, 0)?)?;
        } else if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), ref a) = f
            && a.len() == 1
        {
            trigs.push((k, linear_angle(&a[0], var)?));
        } else if let Expr::Func(FuncKind::Abs, ref a) = f
            && a.len() == 1
            && let Expr::Func(FuncKind::Sin | FuncKind::Cos, ia) = &a[0]
            && ia.len() == 1
        {
            let _ = linear_angle(&ia[0], var)?;
        } else {
            return None;
        }
    }
    if trigs.is_empty() || trigs.len() > 2 {
        return None;
    }
    let (u_kind, u_ang) = trigs.into_iter().next()?;
    Some(ModTerm {
        coeff,
        u_kind,
        u_ang,
    })
}

/// Solves additive extrema lock `sum c_i * f_i(u_i) = M` where `sum |c_i| <= |M|`.
fn try_bounded_sum_lock(input: &Expr, fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Solution> {
    let diff = canon_expand(&diff_expr(fl, fr)).ok()?;
    let prob_per = compute_period(&diff, var)?;
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    let (mut c_sum, mut max_sum, mut atoms) = (0.0, 0.0, Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_sum += eval_f64_const(&t)?;
            continue;
        }
        let b = expr_range_bound(&t, var, 0)?;
        if !b.lo.is_finite() || !b.hi.is_finite() {
            return None;
        }
        max_sum += b.lo.abs().max(b.hi.abs());
        atoms.push((t, b));
    }
    let rhs = -c_sum;
    if atoms.is_empty() || rhs.abs() < max_sum - 1e-8 {
        return None;
    }
    if rhs.abs() > max_sum + 1e-8 {
        return Some(build_no_sol(
            input,
            var,
            "trig_bounded_contradiction",
            Confidence::Proved,
        ));
    }
    let sign = if rhs >= 0.0 { 1.0 } else { -1.0 };
    for (t, b) in &atoms {
        let t_rat = approx_small_rat(if sign > 0.0 { b.hi } else { b.lo })?;
        let eq = Expr::rel(RelOp::Eq, t.clone(), rat_expr(&t_rat));
        if let Some(fams) = solve_periodic_eq(&eq, var) {
            let kept = filter_and_dedup(input, var, &prob_per, fams)?;
            return Some(build_periodic_sol(
                input,
                var,
                &kept,
                "trig_bounded_extrema_lock",
                Confidence::Numeric,
            ));
        }
    }
    None
}

fn approx_small_rat(v: f64) -> Option<Rat> {
    for d in 1..=12i64 {
        let n = (v * d as f64).round() as i64;
        if (v - (n as f64 / d as f64)).abs() < 1e-7 {
            return Rat::new(Int::from_i64(n), Int::from_i64(d)).ok();
        }
    }
    None
}
