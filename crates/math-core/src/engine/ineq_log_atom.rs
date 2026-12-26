//! Single-atom logarithmic inequality substitution `F(log_B(u(x))) op 0`.
//!
//! Reduces inequalities whose variable occurrences live inside commensurate
//! `log_{B_i}(c_i * u(x)^{k_i})` or reciprocal `log_{u(x)^{k_i}}(B_i)` terms
//! (plus GCD-cancelable linear log sums) to an inequality in `t = log_B(u(x))`,
//! solves in `t`, and lifts the verified `t`-intervals back to `x`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Bound, Condition, Endpoint, Expr, Interval, Opts, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::rational::{RationalForm, extract_rational};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{eval_const_rat, scale_vec, vec_to_const_rat};
use super::ineq_extra::{finish, holds, intervals_from_checks, relation, roots_of, sorted_roots};
use super::ineq_log_atom_parse::{LogAtomModel, PrimeVec, extract_model};
use super::ineq_log_sum_parse::has_var_log;
use super::kernels::KernelOutcome;
use super::poly_extract::rat_expr;

type YSpan = (Option<QuadSurd>, bool, Option<QuadSurd>, bool);

/// Solves a single-atom logarithmic inequality `F(log_B(u(x))) op 0`.
pub(super) fn solve_log_atom(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq || !has_var_log(problem, var) {
        return Ok(None);
    }
    let Some(model) = extract_model(op, left, right, var)? else {
        return Ok(None);
    };
    let t_opts = Opts::new().with_target_var(model.t_sym.clone());
    let Ok((t_sol, t_rep)) = super::api::solve_inner(&model.t_ineq, &t_opts) else {
        return Ok(None);
    };
    if !t_rep.passed() {
        return Ok(None);
    }
    let t_ivs = match t_sol.answer {
        Answer::IntervalSet { intervals, .. } => intervals,
        Answer::NoSolution { .. } => Vec::new(),
        _ => return Ok(None),
    };
    let Some(x_ivs) = lift_intervals(&model, &t_ivs, var)? else {
        return Ok(None);
    };
    finish(current, var, x_ivs, model.guards)
}

fn pow_unit_surd(unit_pv: &PrimeVec, t_expr: &Expr) -> Option<QuadSurd> {
    let q = QuadSurd::try_from_expr(t_expr).ok()??;
    if !q.b().is_zero() {
        return None;
    }
    let twice = q.a().checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = twice
        .is_integer()
        .then(|| twice.numer().to_i64())
        .flatten()?;
    if !(-24..=24).contains(&k2) {
        return None;
    }
    let scaled = scale_vec(unit_pv, &Rat::from_i64(k2))?;
    let val_sq = vec_to_const_rat(&scaled)?;
    QuadSurd::from_sqrt_rat(&val_sq).ok()
}

fn pow_unit_expr(unit_rat: &Rat, unit_pv: &PrimeVec, t_expr: &Expr) -> Result<Expr, Unsupported> {
    if let Some(s) = pow_unit_surd(unit_pv, t_expr) {
        return Ok(s.to_expr());
    }
    canon(&Expr::pow(rat_expr(unit_rat), t_expr.clone()))
}

fn half_expr(e: &Expr) -> Result<Expr, Unsupported> {
    let half =
        Rat::new(Int::one(), Int::from_i64(2)).map_err(|_| Unsupported::OutOfScope("rat"))?;
    canon(&Expr::mul(vec![rat_expr(&half), e.clone()]))
}

fn lift_intervals(
    model: &LogAtomModel,
    t_ivs: &[Interval],
    var: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    if t_ivs.is_empty() {
        return Ok(Some(Vec::new()));
    }
    if model.extra_pos_exprs.is_empty() {
        if model.atom_u == Expr::Symbol(var.clone()) {
            return lift_direct_x(model, t_ivs);
        }
        if model.atom_u == Expr::pow(Expr::Symbol(var.clone()), Expr::int(2)) {
            return lift_direct_x_sq(model, t_ivs);
        }
    }
    lift_rational_u(model, t_ivs, var)
}

fn lift_direct_x(
    model: &LogAtomModel,
    t_ivs: &[Interval],
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let mut out = Vec::new();
    for iv in t_ivs {
        let lo = match iv.lower().endpoint() {
            Endpoint::NegInf => Bound::open(Expr::int(0)),
            Endpoint::Finite(e) => {
                let v = pow_unit_expr(&model.unit_rat, &model.unit_pv, e)?;
                if iv.lower().is_inclusive() {
                    Bound::closed(v)
                } else {
                    Bound::open(v)
                }
            }
            Endpoint::PosInf => return Ok(None),
        };
        let hi = match iv.upper().endpoint() {
            Endpoint::PosInf => Bound::pos_inf(),
            Endpoint::Finite(e) => {
                let v = pow_unit_expr(&model.unit_rat, &model.unit_pv, e)?;
                if iv.upper().is_inclusive() {
                    Bound::closed(v)
                } else {
                    Bound::open(v)
                }
            }
            Endpoint::NegInf => return Ok(None),
        };
        let mapped = Interval::new(lo, hi)?;
        if model.need_u_neq_one {
            push_without_val(&mut out, mapped, &Rat::one())?;
        } else {
            out.push(mapped);
        }
    }
    Ok(Some(coalesce_intervals(out, &Condition::empty())?))
}

fn lift_direct_x_sq(
    model: &LogAtomModel,
    t_ivs: &[Interval],
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let mut pos_out = Vec::new();
    for iv in t_ivs {
        let lo = match iv.lower().endpoint() {
            Endpoint::NegInf => Bound::open(Expr::int(0)),
            Endpoint::Finite(e) => {
                let v = pow_unit_expr(&model.unit_rat, &model.unit_pv, &half_expr(e)?)?;
                if iv.lower().is_inclusive() {
                    Bound::closed(v)
                } else {
                    Bound::open(v)
                }
            }
            Endpoint::PosInf => return Ok(None),
        };
        let hi = match iv.upper().endpoint() {
            Endpoint::PosInf => Bound::pos_inf(),
            Endpoint::Finite(e) => {
                let v = pow_unit_expr(&model.unit_rat, &model.unit_pv, &half_expr(e)?)?;
                if iv.upper().is_inclusive() {
                    Bound::closed(v)
                } else {
                    Bound::open(v)
                }
            }
            Endpoint::NegInf => return Ok(None),
        };
        let mapped = Interval::new(lo, hi)?;
        if model.need_u_neq_one {
            push_without_val(&mut pos_out, mapped, &Rat::one())?;
        } else {
            pos_out.push(mapped);
        }
    }
    let mut all = Vec::with_capacity(pos_out.len() * 2);
    for iv in pos_out.iter().rev() {
        let neg_lo = negate_bound(iv.upper())?;
        let neg_hi = negate_bound(iv.lower())?;
        all.push(Interval::new(neg_lo, neg_hi)?);
    }
    all.extend(pos_out);
    Ok(Some(coalesce_intervals(all, &Condition::empty())?))
}

fn negate_bound(b: &Bound) -> Result<Bound, Unsupported> {
    Ok(match b.endpoint() {
        Endpoint::NegInf => Bound::pos_inf(),
        Endpoint::PosInf => Bound::neg_inf(),
        Endpoint::Finite(e) => {
            let neg = canon(&Expr::mul(vec![Expr::int(-1), e.clone()]))?;
            if b.is_inclusive() {
                Bound::closed(neg)
            } else {
                Bound::open(neg)
            }
        }
    })
}

fn push_without_val(out: &mut Vec<Interval>, iv: Interval, val: &Rat) -> Result<(), Unsupported> {
    let ve = rat_expr(val);
    let vs = QuadSurd::from_rat(val);
    let lo_cmp = endpoint_cmp_one(iv.lower().endpoint(), &vs);
    let hi_cmp = endpoint_cmp_one(iv.upper().endpoint(), &vs);
    if lo_cmp == Some(Ordering::Less) && hi_cmp == Some(Ordering::Greater) {
        out.push(Interval::new(iv.lower().clone(), Bound::open(ve.clone()))?);
        out.push(Interval::new(Bound::open(ve), iv.upper().clone())?);
    } else if lo_cmp == Some(Ordering::Equal) && hi_cmp == Some(Ordering::Equal) {
        // Point excluded.
    } else if lo_cmp == Some(Ordering::Equal) {
        out.push(Interval::new(Bound::open(ve), iv.upper().clone())?);
    } else if hi_cmp == Some(Ordering::Equal) {
        out.push(Interval::new(iv.lower().clone(), Bound::open(ve))?);
    } else {
        out.push(iv);
    }
    Ok(())
}

fn endpoint_cmp_one(ep: &Endpoint, one: &QuadSurd) -> Option<Ordering> {
    match ep {
        Endpoint::NegInf => Some(Ordering::Less),
        Endpoint::PosInf => Some(Ordering::Greater),
        Endpoint::Finite(e) => {
            if let Ok(Some(s)) = QuadSurd::try_from_expr(e) {
                return s.checked_sub(one).ok()?.sign_real().ok();
            }
            if let Expr::Pow(b, exp) = e
                && eval_const_rat(b).is_some_and(|r| r > Rat::one())
                && let Ok(Some(es)) = QuadSurd::try_from_expr(exp)
            {
                return es.sign_real().ok();
            }
            None
        }
    }
}

fn build_y_spans(
    model: &LogAtomModel,
    t_ivs: &[Interval],
    u_rf: &RationalForm,
    crit: &mut Vec<QuadSurd>,
) -> Result<Option<Vec<YSpan>>, Unsupported> {
    let mut spans = Vec::with_capacity(t_ivs.len());
    for iv in t_ivs {
        let lo_y = match iv.lower().endpoint() {
            Endpoint::NegInf => Some(QuadSurd::from_rat(&Rat::zero())),
            Endpoint::Finite(e) => {
                let Some(y) = pow_unit_surd(&model.unit_pv, e) else {
                    return Ok(None);
                };
                if !collect_u_eq_y(&u_rf.numer, &u_rf.denom, &y, crit)? {
                    return Ok(None);
                }
                Some(y)
            }
            Endpoint::PosInf => return Ok(None),
        };
        let hi_y = match iv.upper().endpoint() {
            Endpoint::PosInf => None,
            Endpoint::Finite(e) => {
                let Some(y) = pow_unit_surd(&model.unit_pv, e) else {
                    return Ok(None);
                };
                if !collect_u_eq_y(&u_rf.numer, &u_rf.denom, &y, crit)? {
                    return Ok(None);
                }
                Some(y)
            }
            Endpoint::NegInf => return Ok(None),
        };
        let lo_inc =
            matches!(iv.lower().endpoint(), Endpoint::Finite(_)) && iv.lower().is_inclusive();
        let hi_inc =
            matches!(iv.upper().endpoint(), Endpoint::Finite(_)) && iv.upper().is_inclusive();
        spans.push((lo_y, lo_inc, hi_y, hi_inc));
    }
    Ok(Some(spans))
}

fn in_any_span(uv: &QuadSurd, spans: &[YSpan]) -> Result<bool, Unsupported> {
    for (lo, lo_c, hi, hi_c) in spans {
        let ok_lo = match lo {
            None => true,
            Some(v) => holds(
                if *lo_c { RelOp::Ge } else { RelOp::Gt },
                uv.checked_sub(v)?.sign_real()?,
            ),
        };
        let ok_hi = match hi {
            None => true,
            Some(v) => holds(
                if *hi_c { RelOp::Le } else { RelOp::Lt },
                uv.checked_sub(v)?.sign_real()?,
            ),
        };
        if ok_lo && ok_hi {
            return Ok(true);
        }
    }
    Ok(false)
}

fn lift_rational_u(
    model: &LogAtomModel,
    t_ivs: &[Interval],
    var: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Some(u_rf) = extract_rational(&model.atom_u, var)? else {
        return Ok(None);
    };
    let mut crit = roots_of(&u_rf.numer)?;
    crit.extend(roots_of(&u_rf.denom)?);
    if model.need_u_neq_one {
        crit.extend(roots_of(&u_rf.numer.checked_sub(&u_rf.denom)?)?);
    }
    let Some(y_spans) = build_y_spans(model, t_ivs, &u_rf, &mut crit)? else {
        return Ok(None);
    };
    let mut extra_rfs = Vec::new();
    for e in &model.extra_pos_exprs {
        let Some(rf) = extract_rational(e, var)? else {
            return Ok(None);
        };
        crit.extend(roots_of(&rf.numer)?);
        crit.extend(roots_of(&rf.denom)?);
        extra_rfs.push(rf);
    }
    let critical = sorted_roots(crit)?;
    let one = QuadSurd::from_rat(&Rat::one());
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let dn = u_rf.denom.eval_surd(pt)?;
        if dn.sign_real()? == Ordering::Equal {
            return Ok(false);
        }
        let uv = u_rf.numer.eval_surd(pt)?.checked_div(&dn)?;
        if uv.sign_real()? != Ordering::Greater
            || (model.need_u_neq_one && uv.checked_sub(&one)?.sign_real()? == Ordering::Equal)
        {
            return Ok(false);
        }
        for rf in &extra_rfs {
            let d = rf.denom.eval_surd(pt)?;
            if d.sign_real()? == Ordering::Equal
                || rf.numer.eval_surd(pt)?.checked_div(&d)?.sign_real()? != Ordering::Greater
            {
                return Ok(false);
            }
        }
        in_any_span(&uv, &y_spans)
    };
    Ok(Some(intervals_from_checks(&critical, check_pt, check_pt)?))
}

fn collect_u_eq_y(
    num: &UniPoly,
    den: &UniPoly,
    y: &QuadSurd,
    crit: &mut Vec<QuadSurd>,
) -> Result<bool, Unsupported> {
    if y.b().is_zero() {
        let diff = num.checked_sub(&den.checked_scale(y.a())?)?;
        crit.extend(roots_of(&diff)?);
        return Ok(true);
    }
    if num.degree().unwrap_or(0) <= 1 && den.degree().unwrap_or(0) <= 1 {
        let a = QuadSurd::from_rat(&num.coeff(1))
            .checked_sub(&y.checked_mul(&QuadSurd::from_rat(&den.coeff(1)))?)?;
        let b = QuadSurd::from_rat(&num.coeff(0))
            .checked_sub(&y.checked_mul(&QuadSurd::from_rat(&den.coeff(0)))?)?;
        if a.sign_real()? != Ordering::Equal {
            crit.push(
                b.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))?
                    .checked_div(&a)?,
            );
        }
        return Ok(true);
    }
    Ok(false)
}
