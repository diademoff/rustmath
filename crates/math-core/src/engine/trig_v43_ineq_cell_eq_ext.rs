//! Periodic family solvers and `[0, T)` expansion for `trig_v43_ineq_cell_eq`.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, FuncKind, Opts, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::cell_eq::{fold_pythag_sum, scaled_single_circ};
use super::eval_num::{const_f64, flatten_add, flatten_mul};
use super::ext::{
    PeriodKind, diff_expr, linear_angle, neg_expr, period_expr, period_f64, pi_expr,
    scale_period_to_x, shift_angle_to_x,
};
use crate::engine::m3_trig_eq_values::{self, ValueFamilies};

pub(super) fn solve_eq_families(
    eq: &Expr,
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    if let Some(fams) = solve_sym_sc_quad(l, r, var) {
        return Some(fams);
    }
    let sub_opts = Opts::new()
        .with_target_var(var.clone())
        .with_preview_only(true);
    let diff = canon(&diff_expr(l, r)).ok()?;
    let exp = canon_expand(&diff).unwrap_or_else(|_| diff.clone());
    let dbl_cos = rewrite_cos2_to_cos_sq(&exp);
    for cand in [
        eq.clone(),
        Expr::rel(RelOp::Eq, diff, Expr::int(0)),
        Expr::rel(RelOp::Eq, exp, Expr::int(0)),
        Expr::rel(RelOp::Eq, dbl_cos, Expr::int(0)),
    ] {
        if let Ok((sol, _)) = crate::engine::api::solve_inner(&cand, &sub_opts) {
            match sol.answer {
                Answer::PeriodicSet { families, .. } => {
                    return Some(families.into_iter().map(|f| (f.base, f.period)).collect());
                }
                Answer::NoSolution { .. } => return Some(Vec::new()),
                _ => {}
            }
        }
    }
    solve_basic_linear_trig_eq(&diff_expr(l, r), var)
        .or_else(|| solve_cos_sq_const(&diff_expr(l, r), var))
}

/// Solves `a * func(slope*x + shift) + c = 0` including `pi`-scaled slopes.
fn solve_basic_linear_trig_eq(diff: &Expr, var: &SymbolId) -> Option<Vec<(Expr, Expr)>> {
    let exp = canon_expand(diff).ok()?;
    let mut terms = Vec::new();
    flatten_add(&exp, &mut terms);
    let (mut c0, mut found) = (QuadSurd::from_rat(&Rat::zero()), None);
    for t in terms {
        if !t.free_symbols().contains(var) {
            c0 = c0
                .checked_add(&QuadSurd::try_from_expr(&canon(t).ok()?).ok()??)
                .ok()?;
            continue;
        }
        let (coeff, fk, arg) = scaled_single_circ(t)?;
        if !matches!(
            fk,
            FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot
        ) {
            return None;
        }
        match &mut found {
            None => found = Some((coeff, fk, arg)),
            Some((fc, k, a)) if *k == fk && *a == arg => *fc = fc.checked_add(&coeff).ok()?,
            _ => return None,
        }
    }
    let (coeff, fk, arg) = found?;
    if coeff.is_zero() {
        return None;
    }
    let lin = linear_angle(&arg, var)?;
    let val = c0
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?
        .checked_div(&coeff)
        .ok()?;
    let ValueFamilies::Families(u_fams) = m3_trig_eq_values::solve_value(fk, &val) else {
        return Some(Vec::new());
    };
    let unit_pi = if matches!(fk, FuncKind::Tan | FuncKind::Cot) {
        1
    } else {
        2
    };
    let per_e = period_expr(&scale_period_to_x(unit_pi, &lin)?);
    u_fams
        .into_iter()
        .map(|(ub, _)| Some((shift_angle_to_x(&ub, &lin)?, per_e.clone())))
        .collect()
}

/// Solves `(sin(u) + cos(u) - 1)^2 - 4*sin(u)*cos(u) = 0` -> `sin(u) + cos(u) = 1`.
fn solve_sym_sc_quad(l: &Expr, r: &Expr, var: &SymbolId) -> Option<Vec<(Expr, Expr)>> {
    let diff = canon_expand(&diff_expr(l, r)).ok()?;
    let simp = fold_pythag_sum(&diff);
    let u = Expr::Symbol(var.clone());
    let test = canon_expand(&Expr::add(vec![
        Expr::int(2),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Sin, vec![u.clone()]),
        ]),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Cos, vec![u.clone()]),
        ]),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Sin, vec![u.clone()]),
            Expr::func(FuncKind::Cos, vec![u]),
        ]),
    ]))
    .ok()?;
    if simp == test || canon_expand(&neg_expr(simp)).ok() == Some(test) {
        let two_pi = pi_expr(&Rat::from_i64(2));
        let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
        return Some(vec![(Expr::int(0), two_pi.clone()), (half_pi, two_pi)]);
    }
    None
}

fn rewrite_cos2_to_cos_sq(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 => {
            if let Some(half) = half_of_double(&a[0]) {
                return Expr::add(vec![
                    Expr::mul(vec![
                        Expr::int(2),
                        Expr::pow(Expr::func(FuncKind::Cos, vec![half]), Expr::int(2)),
                    ]),
                    Expr::int(-1),
                ]);
            }
            expr.clone()
        }
        Expr::Add(xs) => canon_expand(&Expr::add(xs.iter().map(rewrite_cos2_to_cos_sq).collect()))
            .unwrap_or_else(|_| expr.clone()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(rewrite_cos2_to_cos_sq).collect()),
        Expr::Pow(b, e) => Expr::pow(rewrite_cos2_to_cos_sq(b), rewrite_cos2_to_cos_sq(e)),
        _ => expr.clone(),
    }
}

fn half_of_double(arg: &Expr) -> Option<Expr> {
    let Expr::Mul(xs) = arg else {
        return None;
    };
    let (mut found, mut rest) = (false, Vec::new());
    for x in xs {
        if !found && *x == Expr::int(2) {
            found = true;
        } else {
            rest.push(x.clone());
        }
    }
    found.then(|| {
        if rest.len() == 1 {
            rest.remove(0)
        } else {
            Expr::mul(rest)
        }
    })
}

/// Solves `a*cos^2(x) + c = 0` with surd root `+-sqrt(-c/a)`.
fn solve_cos_sq_const(diff: &Expr, var: &SymbolId) -> Option<Vec<(Expr, Expr)>> {
    let rw = canon_expand(&rewrite_cos2_to_cos_sq(diff)).ok()?;
    let mut terms = Vec::new();
    flatten_add(&rw, &mut terms);
    let (mut c2, mut c0) = (Rat::zero(), Rat::zero());
    let cos_x = Expr::func(FuncKind::Cos, vec![Expr::Symbol(var.clone())]);
    for t in terms {
        if let Some(r) = crate::canon::eval::as_rat(&canon(t).ok()?) {
            c0 = c0.checked_add(&r).ok()?;
            continue;
        }
        let mut fs = Vec::new();
        flatten_mul(t, &mut fs);
        let (mut coeff, mut seen) = (Rat::one(), false);
        for f in fs {
            if let Some(r) = crate::canon::eval::as_rat(&canon(f).ok()?) {
                coeff = coeff.checked_mul(&r).ok()?;
            } else if !seen && matches!(f, Expr::Pow(b, e) if **b == cos_x && **e == Expr::int(2)) {
                seen = true;
            } else {
                return None;
            }
        }
        if !seen {
            return None;
        }
        c2 = c2.checked_add(&coeff).ok()?;
    }
    if c2.is_zero() {
        return None;
    }
    let val_sq = c0.neg_val().checked_div(&c2).ok()?;
    if val_sq.is_negative() || val_sq > Rat::one() {
        return Some(Vec::new());
    }
    let pos = QuadSurd::from_sqrt_rat(&val_sq).ok()?;
    let neg = pos
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?;
    let mut out = Vec::new();
    for v in [pos, neg] {
        if let ValueFamilies::Families(fams) = m3_trig_eq_values::solve_value(FuncKind::Cos, &v) {
            out.extend(fams);
        }
    }
    Some(out)
}

pub(super) fn expand_fams_mod(
    fams: &[(Expr, Expr)],
    period: &PeriodKind,
    out: &mut Vec<(Expr, f64)>,
) {
    let Some(t_val) = period_f64(period) else {
        return;
    };
    for (base, fp) in fams {
        let (Some(bv), Some(pv)) = (const_f64(base), const_f64(fp)) else {
            continue;
        };
        if pv <= 1e-12 {
            continue;
        }
        let k_min = ((-bv) / pv).floor() as i64 - 1;
        let k_max = ((t_val - bv) / pv).ceil() as i64 + 1;
        if k_max - k_min > 64 {
            continue;
        }
        for k in k_min..=k_max {
            let v = bv + (k as f64) * pv;
            if v >= -1e-9 && v < t_val - 1e-9 {
                let raw = if k == 0 {
                    base.clone()
                } else {
                    Expr::add(vec![
                        base.clone(),
                        Expr::mul(vec![fp.clone(), Expr::int(k)]),
                    ])
                };
                out.push((canon(&raw).unwrap_or(raw), if v < 0.0 { 0.0 } else { v }));
            }
        }
    }
}
