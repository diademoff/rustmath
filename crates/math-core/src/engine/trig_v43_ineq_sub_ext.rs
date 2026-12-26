//! Route 3B (monotonic inverse-trig comparisons) and Route 3C (factored
//! inv-trig + log + poly inequalities).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Expr, FuncKind, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::eval_num::{const_f64, flatten_add, flatten_mul, has_trig_or_inv, is_inv_trig};
use super::ext::{finalize_direct, finalize_subproof, neg_expr, rat_expr, sum_expr};
use super::sub::split_scaled_inv;
use crate::engine::ineq_extra::{flip_op, holds, intervals_from_checks, roots_of, sorted_roots};

/// Route 3B: monotonic `inv_trig(A) op inv_trig(B)` or `inv_trig(A) op c`.
pub(super) fn try_inv_trig_mono(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    sub_opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(reduced) = build_mono_reduced(op, left, right) else {
        return Ok(None);
    };
    if has_trig_or_inv(&reduced) {
        return Ok(None);
    }
    let Ok((sub_sol, _)) = crate::engine::api::solve_with_report(&reduced, sub_opts) else {
        return Ok(None);
    };
    Ok(finalize_subproof(input, var, &sub_sol, "inv_trig_monotone"))
}

fn build_mono_reduced(op: RelOp, left: &Expr, right: &Expr) -> Option<Expr> {
    match (left, right) {
        (Expr::Func(k1, a1), Expr::Func(k2, a2))
            if k1 == k2 && is_inv_trig(*k1) && a1.len() == 1 && a2.len() == 1 =>
        {
            let eff = if matches!(k1, FuncKind::Asin | FuncKind::Atan) {
                op
            } else {
                flip_op(op)
            };
            let main = Expr::rel(eff, a1[0].clone(), a2[0].clone());
            Some(if matches!(k1, FuncKind::Asin | FuncKind::Acos) {
                Expr::system(vec![
                    main,
                    Expr::rel(RelOp::Ge, a1[0].clone(), Expr::int(-1)),
                    Expr::rel(RelOp::Le, a1[0].clone(), Expr::int(1)),
                    Expr::rel(RelOp::Ge, a2[0].clone(), Expr::int(-1)),
                    Expr::rel(RelOp::Le, a2[0].clone(), Expr::int(1)),
                ])
            } else {
                main
            })
        }
        (Expr::Func(k, a), c) if is_inv_trig(*k) && a.len() == 1 && c.free_symbols().is_empty() => {
            inv_vs_const_system(*k, &a[0], op, c)
        }
        (c, Expr::Func(k, a)) if is_inv_trig(*k) && a.len() == 1 && c.free_symbols().is_empty() => {
            inv_vs_const_system(*k, &a[0], flip_op(op), c)
        }
        _ => None,
    }
}

fn inv_vs_const_system(k: FuncKind, u: &Expr, op: RelOp, c: &Expr) -> Option<Expr> {
    let cv = const_f64(c)?;
    let (half_pi, pi) = (core::f64::consts::FRAC_PI_2, core::f64::consts::PI);
    let (in_range, trig_k, eff) = match k {
        FuncKind::Asin => (
            (-half_pi - 1e-12..=half_pi + 1e-12).contains(&cv),
            FuncKind::Sin,
            op,
        ),
        FuncKind::Acos => (
            (-1e-12..=pi + 1e-12).contains(&cv),
            FuncKind::Cos,
            flip_op(op),
        ),
        FuncKind::Atan => (
            cv > -half_pi + 1e-12 && cv < half_pi - 1e-12,
            FuncKind::Tan,
            op,
        ),
        FuncKind::Acot => (cv > 1e-12 && cv < pi - 1e-12, FuncKind::Cot, flip_op(op)),
        _ => return None,
    };
    if !in_range {
        return None;
    }
    let val = canon(&Expr::func(trig_k, vec![c.clone()])).ok()?;
    let _ = QuadSurd::try_from_expr(&val).ok()??;
    let main = Expr::rel(eff, u.clone(), val);
    Some(if matches!(k, FuncKind::Asin | FuncKind::Acos) {
        Expr::system(vec![
            main,
            Expr::rel(RelOp::Ge, u.clone(), Expr::int(-1)),
            Expr::rel(RelOp::Le, u.clone(), Expr::int(1)),
        ])
    } else {
        main
    })
}

struct MonoFactor {
    sign_poly: Option<UniPoly>,
    linear_surd: Option<(UniPoly, QuadSurd, bool)>,
    dom_ge: Vec<UniPoly>,
    dom_gt: Vec<UniPoly>,
    in_denom: bool,
    is_inv: bool,
}

/// Route 3C: solves factored products/quotients of monotonic inv-trig, log, and poly factors.
pub(super) fn try_inv_trig_factored(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((final_op, factors)) = parse_factored_list(op, left, right, var) else {
        return Ok(None);
    };
    let critical = collect_factor_crits(&factors)?;
    let eval_pt = |pt: &QuadSurd| eval_factors(final_op, &factors, pt);
    let intervals = intervals_from_checks(&critical, eval_pt, eval_pt)?;
    let ans = if intervals.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::IntervalSet {
            var: var.clone(),
            intervals,
        }
    };
    Ok(finalize_direct(
        input,
        var,
        ans,
        "inv_trig_factored",
        MethodId::InequalityTranscendental,
    ))
}

fn parse_factored_list(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, Vec<MonoFactor>)> {
    let (expr, eff_op) = if *right == Expr::int(0) {
        (left, op)
    } else if *left == Expr::int(0) {
        (right, flip_op(op))
    } else {
        return None;
    };
    let mut raw = Vec::new();
    flatten_mul(expr, &mut raw);
    let (mut factors, mut sign_flip) = (Vec::new(), false);
    for f in raw {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            if r.is_zero() {
                return None;
            }
            if r.is_negative() {
                sign_flip = !sign_flip;
            }
            continue;
        }
        let (base, in_denom) = match f {
            Expr::Pow(b, e) if **e == Expr::int(-1) => (b.as_ref(), true),
            other => (other, false),
        };
        factors.push(parse_mono_factor(base, var, in_denom)?);
    }
    factors
        .iter()
        .any(|f| f.is_inv)
        .then_some((if sign_flip { flip_op(eff_op) } else { eff_op }, factors))
}

fn collect_factor_crits(factors: &[MonoFactor]) -> Result<Vec<QuadSurd>, Unsupported> {
    let mut crit = Vec::new();
    for mf in factors {
        if let Some(p) = &mf.sign_poly {
            crit.extend(roots_of(p)?);
        }
        if let Some((lin, val, _)) = &mf.linear_surd {
            let (a, b) = (lin.coeff(1), lin.coeff(0));
            if !a.is_zero() {
                let root = val
                    .checked_sub(&QuadSurd::from_rat(&b))?
                    .checked_div(&QuadSurd::from_rat(&a))?;
                crit.push(root);
            }
        }
        for p in mf.dom_ge.iter().chain(&mf.dom_gt) {
            crit.extend(roots_of(p)?);
        }
    }
    sorted_roots(crit)
}

fn eval_factors(op: RelOp, factors: &[MonoFactor], pt: &QuadSurd) -> Result<bool, Unsupported> {
    let mut total = Ordering::Greater;
    for mf in factors {
        for p in &mf.dom_ge {
            if p.eval_surd(pt)?.sign_real()? == Ordering::Less {
                return Ok(false);
            }
        }
        for p in &mf.dom_gt {
            if p.eval_surd(pt)?.sign_real()? != Ordering::Greater {
                return Ok(false);
            }
        }
        let s = if let Some(p) = &mf.sign_poly {
            p.eval_surd(pt)?.sign_real()?
        } else if let Some((lin, val, rev)) = &mf.linear_surd {
            let ord = lin.eval_surd(pt)?.cmp_real(val)?;
            if *rev { ord.reverse() } else { ord }
        } else {
            Ordering::Greater
        };
        if s == Ordering::Equal {
            if mf.in_denom {
                return Ok(false);
            }
            total = Ordering::Equal;
        } else if s == Ordering::Less && total != Ordering::Equal {
            total = total.reverse();
        }
    }
    Ok(holds(op, total))
}

fn parse_mono_factor(expr: &Expr, var: &SymbolId, in_denom: bool) -> Option<MonoFactor> {
    if let Ok(Some(p)) = UniPoly::from_expr(expr, var) {
        return Some(MonoFactor {
            sign_poly: Some(p),
            linear_surd: None,
            dom_ge: Vec::new(),
            dom_gt: Vec::new(),
            in_denom,
            is_inv: false,
        });
    }
    parse_inv_shift_factor(expr, var, in_denom)
        .or_else(|| parse_log_shift_factor(expr, var, in_denom))
}

fn parse_inv_shift_factor(expr: &Expr, var: &SymbolId, in_denom: bool) -> Option<MonoFactor> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut inv_part, mut c_terms) = (None, Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_terms.push(t.clone());
            continue;
        }
        let (sc, k, u) = split_scaled_inv(t)?;
        if inv_part.is_some() || sc.is_zero() {
            return None;
        }
        inv_part = Some((k, u, sc));
    }
    let (k, arg, coeff) = inv_part?;
    let c_expr = canon(&Expr::mul(vec![
        neg_expr(sum_expr(c_terms)),
        rat_expr(&Rat::one().checked_div(&coeff).ok()?),
    ]))
    .ok()?;
    let (trig_k, rev) = inv_shift_trig_dir(k, const_f64(&c_expr)?, coeff.is_negative())?;
    let target =
        QuadSurd::try_from_expr(&canon(&Expr::func(trig_k, vec![c_expr])).ok()?).ok()??;
    let p = UniPoly::from_expr(&arg, var).ok()??;
    let mut dom_ge = Vec::new();
    if matches!(k, FuncKind::Asin | FuncKind::Acos) {
        dom_ge.push(UniPoly::one().checked_sub(&p.checked_mul(&p).ok()?).ok()?);
    }
    let (sign_poly, linear_surd) = if target.b().is_zero() {
        let diff = p.checked_sub(&UniPoly::constant(target.a().clone())).ok()?;
        (
            Some(if rev { diff.checked_neg().ok()? } else { diff }),
            None,
        )
    } else if p.degree() == Some(1) {
        (None, Some((p, target, rev)))
    } else {
        return None;
    };
    Some(MonoFactor {
        sign_poly,
        linear_surd,
        dom_ge,
        dom_gt: Vec::new(),
        in_denom,
        is_inv: true,
    })
}

fn inv_shift_trig_dir(k: FuncKind, cv: f64, neg_coeff: bool) -> Option<(FuncKind, bool)> {
    let (half_pi, pi) = (core::f64::consts::FRAC_PI_2, core::f64::consts::PI);
    let (trig_k, rev) = match k {
        FuncKind::Asin if (-half_pi..=half_pi).contains(&cv) => (FuncKind::Sin, false),
        FuncKind::Acos if (0.0..=pi).contains(&cv) => (FuncKind::Cos, true),
        FuncKind::Atan if cv > -half_pi && cv < half_pi => (FuncKind::Tan, false),
        FuncKind::Acot if cv > 0.0 && cv < pi => (FuncKind::Cot, true),
        _ => return None,
    };
    Some((trig_k, if neg_coeff { !rev } else { rev }))
}

fn parse_log_shift_factor(expr: &Expr, var: &SymbolId, in_denom: bool) -> Option<MonoFactor> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut log_part, mut c_val) = (None, Rat::zero());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_val = c_val
                .checked_add(&crate::canon::eval::as_rat(&canon(t).ok()?)?)
                .ok()?;
            continue;
        }
        let (sc, arg, base) = extract_scaled_log(t)?;
        if log_part.is_some() {
            return None;
        }
        log_part = Some((arg, base, sc));
    }
    let (arg, base, sc) = log_part?;
    let p = UniPoly::from_expr(arg, var).ok()??;
    let rhs = c_val.neg_val().checked_div(&sc).ok()?;
    let b_surd = QuadSurd::try_from_expr(&canon(&base).ok()?).ok()??;
    let b_gt_1 = b_surd.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok()? == Ordering::Greater;
    if !b_surd.b().is_zero() || !rhs.is_integer() {
        return None;
    }
    let exp = i32::try_from(rhs.numer().to_i64()?).ok()?;
    let thresh = b_surd.a().checked_pow(exp).ok()?;
    let mut diff = p.checked_sub(&UniPoly::constant(thresh)).ok()?;
    if b_gt_1 == sc.is_negative() {
        diff = diff.checked_neg().ok()?;
    }
    Some(MonoFactor {
        sign_poly: Some(diff),
        linear_surd: None,
        dom_ge: Vec::new(),
        dom_gt: vec![p],
        in_denom,
        is_inv: false,
    })
}

fn extract_scaled_log(expr: &Expr) -> Option<(Rat, &Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((Rat::one(), &a[0], Expr::int(10))),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[1].free_symbols().is_empty() => {
            Some((Rat::one(), &a[0], a[1].clone()))
        }
        Expr::Mul(xs) if xs.len() == 2 => {
            let (r, rest) = if let Some(r) = crate::canon::eval::as_rat(&xs[0]) {
                (r, &xs[1])
            } else {
                (crate::canon::eval::as_rat(&xs[1])?, &xs[0])
            };
            let (s, a, b) = extract_scaled_log(rest)?;
            Some((r.checked_mul(&s).ok()?, a, b))
        }
        _ => None,
    }
}
