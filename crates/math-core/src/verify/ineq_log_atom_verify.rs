//! Independent TCB verifier for single-atom logarithmic substitution
//! inequalities `F(log_B(u(x))) op 0`.
//!
//! Zero `solver` / `canon::canon` / `poly::factor` imports: independently
//! extracts `(B_unit, u(x), F(t), guards)` directly from `ctx.original_problem`,
//! checks every required domain guard is present in `ctx.active_domain`, and
//! certifies the claimed `x`-intervals via exact inverse-log projection into
//! `F(t) op 0` (verified by `ineq_verify`) or Sturm-certified `u(x) = B^{t_i}`
//! sign-chart reconstruction.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Bound, Condition, Constraint, Domain, Endpoint, Expr, FuncKind, Interval, RelOp, Step,
    SymbolId, VerifyFailure,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::eval;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, rat_prime_vec, vec_ratio,
};
use super::ineq_log_atom_verify_parse::{LogAtomSpec, PrimeVec, extract_spec};
use super::ineq_log_sum_parse::has_var_log;
use super::interval_scan::rel_parts;
use super::obligations::VerificationContext;

#[path = "ineq_log_atom_verify_rat.rs"]
mod rat;

/// Independently verifies a single-atom log-substitution inequality.
pub(super) fn check_log_atom_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq || !has_var_log(ctx.original_problem, var) {
        return None;
    }
    let spec = extract_spec(op, left, right, var)?;
    if !guards_present(ctx, &spec) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    if spec.extra_pos_exprs.is_empty() {
        if spec.atom_u == Expr::Symbol(var.clone()) {
            return Some(verify_direct_x(&spec, claimed, false));
        }
        if eval::eval_diff_is_zero(
            &spec.atom_u,
            &Expr::pow(Expr::Symbol(var.clone()), Expr::int(2)),
        ) {
            return Some(verify_direct_x_sq(&spec, claimed));
        }
    }
    rat::verify_rational_u(&spec, var, claimed)
}

/// Independently certifies that a single-atom log inequality has no real solutions.
pub(crate) fn check_log_atom_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq || !has_var_log(problem, var) {
        return false;
    }
    let Some(spec) = extract_spec(op, left, right, var) else {
        return false;
    };
    if super::ineq_trans_verify::proves_ineq_empty(&spec.t_ineq, &spec.t_sym) {
        return true;
    }
    if let Some(t_ivs) = rat::expected_t_poly_rat(&spec) {
        return rat::expected_x_rational(&spec, &t_ivs, var).is_some_and(|xs| xs.is_empty());
    }
    false
}

fn guards_present(ctx: &VerificationContext<'_>, spec: &LogAtomSpec) -> bool {
    let has_pos = |t: &Expr| {
        ctx.active_domain.constraints.iter().any(|c| match c {
            Constraint::Positive(e) => {
                eval::eval_diff_is_zero(e, t)
                    || super::exp_subst_common::opaque_diff_is_zero(e, t)
                    || e == t
            }
            _ => false,
        })
    };
    let has_neq = |t: &Expr| {
        let neg = Expr::mul(vec![Expr::int(-1), t.clone()]);
        ctx.active_domain.constraints.iter().any(|c| match c {
            Constraint::NonZero(e) => {
                eval::eval_diff_is_zero(e, t)
                    || eval::eval_diff_is_zero(e, &neg)
                    || super::exp_subst_common::opaque_diff_is_zero(e, t)
                    || e == t
            }
            _ => false,
        })
    };
    spec.req_pos.iter().all(has_pos) && spec.req_neq.iter().all(has_neq)
}

fn collect_sqrt_guards(expr: &Expr, domain: &mut Domain) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            domain
                .constraints
                .insert(Constraint::non_negative(args[0].clone()));
            collect_sqrt_guards(&args[0], domain);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_sqrt_guards(x, domain));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_sqrt_guards(a, domain);
            collect_sqrt_guards(b, domain);
        }
        _ => {}
    }
}

fn verify_direct_x_sq(spec: &LogAtomSpec, claimed: &[Interval]) -> Option<VerifyFailure> {
    if !claimed.len().is_multiple_of(2) {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let half = claimed.len() / 2;
    let (neg_half, pos_half) = claimed.split_at(half);
    for (neg_iv, pos_iv) in neg_half.iter().rev().zip(pos_half.iter()) {
        if !bounds_negated_match(neg_iv.lower(), pos_iv.upper())
            || !bounds_negated_match(neg_iv.upper(), pos_iv.lower())
        {
            return Some(VerifyFailure::IntervalSignMismatch);
        }
    }
    verify_direct_x(spec, pos_half, true)
}

fn bounds_negated_match(neg_b: &Bound, pos_b: &Bound) -> bool {
    if neg_b.is_inclusive() != pos_b.is_inclusive() {
        return false;
    }
    match (neg_b.endpoint(), pos_b.endpoint()) {
        (Endpoint::NegInf, Endpoint::PosInf) | (Endpoint::PosInf, Endpoint::NegInf) => true,
        (Endpoint::Finite(a), Endpoint::Finite(b)) => {
            let sum = Expr::add(vec![a.clone(), b.clone()]);
            eval::eval_diff_is_zero(&sum, &Expr::int(0))
                || super::exp_subst_common::opaque_diff_is_zero(&sum, &Expr::int(0))
        }
        _ => false,
    }
}

fn verify_direct_x(
    spec: &LogAtomSpec,
    claimed: &[Interval],
    double_t: bool,
) -> Option<VerifyFailure> {
    let mut t_raw = Vec::with_capacity(claimed.len());
    for iv in claimed {
        let lo = map_x_bound_to_t(iv.lower(), &spec.unit_rat, &spec.unit_pv, true, double_t)?;
        let hi = map_x_bound_to_t(iv.upper(), &spec.unit_rat, &spec.unit_pv, false, double_t)?;
        let Ok(t_iv) = Interval::new(lo, hi) else {
            return Some(VerifyFailure::IntervalSignMismatch);
        };
        t_raw.push(t_iv);
    }
    if spec.need_u_neq_one && intervals_contain_zero(&t_raw) {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let Ok(t_ivs) = coalesce_intervals(t_raw, &Condition::empty()) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    let mut t_domain = Domain::real();
    collect_sqrt_guards(&spec.t_ineq, &mut t_domain);
    if spec.need_u_neq_one {
        t_domain
            .constraints
            .insert(Constraint::non_zero(Expr::Symbol(spec.t_sym.clone())));
    }
    let t_answer = Answer::IntervalSet {
        var: spec.t_sym.clone(),
        intervals: t_ivs,
    };
    let t_targets = [spec.t_sym.clone()];
    let t_ctx = VerificationContext::new(
        &spec.t_ineq,
        Some(&spec.t_sym),
        &t_targets,
        &t_domain,
        Some(&t_answer),
    );
    let dummy_step = Step {
        rule: crate::ast::RuleId::new("log_atom_t"),
        before: spec.t_ineq.clone(),
        after: spec.t_ineq.clone(),
        obligation: crate::ast::Obligation::IntervalSignProof,
        confidence: crate::ast::Confidence::Proved,
        args: Vec::new(),
        kind: crate::ast::StepKind::Conclusion,
        detail: None,
        substeps: Vec::new(),
    };
    super::ineq_verify::check_interval_sign_proof(&t_ctx, &dummy_step)
}

fn intervals_contain_zero(ivs: &[Interval]) -> bool {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let cmp_zero = |ep: &Endpoint| match ep {
        Endpoint::NegInf => Some(Ordering::Less),
        Endpoint::PosInf => Some(Ordering::Greater),
        Endpoint::Finite(e) => QuadSurd::try_from_expr(e)
            .ok()
            .flatten()
            .and_then(|s| s.checked_sub(&zero).ok()?.sign_real().ok()),
    };
    ivs.iter().any(|iv| {
        let lo_ok = match cmp_zero(iv.lower().endpoint()) {
            Some(Ordering::Less) => true,
            Some(Ordering::Equal) => iv.lower().is_inclusive(),
            _ => false,
        };
        let hi_ok = match cmp_zero(iv.upper().endpoint()) {
            Some(Ordering::Greater) => true,
            Some(Ordering::Equal) => iv.upper().is_inclusive(),
            _ => false,
        };
        lo_ok && hi_ok
    })
}

fn map_x_bound_to_t(
    bound: &Bound,
    unit_rat: &Rat,
    unit_pv: &PrimeVec,
    is_lower: bool,
    double_t: bool,
) -> Option<Bound> {
    match bound.endpoint() {
        Endpoint::NegInf => None,
        Endpoint::PosInf => (!is_lower).then(Bound::pos_inf),
        Endpoint::Finite(e) => {
            if eval_const_exp_rat(e, 0).is_some_and(|r| r.is_zero()) {
                return (is_lower && !bound.is_inclusive()).then(Bound::neg_inf);
            }
            let raw_t = invert_unit_pow(e, unit_rat, unit_pv)?;
            let t_e = if double_t {
                Expr::mul(vec![Expr::int(2), raw_t])
            } else {
                raw_t
            };
            Some(if bound.is_inclusive() {
                Bound::closed(t_e)
            } else {
                Bound::open(t_e)
            })
        }
    }
}

fn invert_unit_pow(expr: &Expr, unit_rat: &Rat, unit_pv: &PrimeVec) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && eval_const_exp_rat(b, 0).as_ref() == Some(unit_rat)
    {
        return Some(e.as_ref().clone());
    }
    if let Expr::Func(FuncKind::Root, args) = expr
        && args.len() == 2
        && let Some(n) = eval_const_exp_rat(&args[0], 0).filter(Rat::is_integer)
        && let Some(bp) = const_base_primes(&args[1])
        && let Some(k) = vec_ratio(&bp, unit_pv)
    {
        return Some(rat_expr(&k.checked_div(&n).ok()?));
    }
    if let Some(bp) = const_base_primes(expr)
        && let Some(k) = vec_ratio(&bp, unit_pv)
    {
        return Some(rat_expr(&k));
    }
    if let Ok(Some(s)) = QuadSurd::try_from_expr(expr)
        && s.sign_real().ok() == Some(Ordering::Greater)
    {
        let sq = s.checked_mul(&s).ok()?;
        if sq.b().is_zero()
            && let Some(pv) = rat_prime_vec(sq.a())
            && let Some(k2) = vec_ratio(&pv, unit_pv)
        {
            let k = k2.checked_div(&Rat::from_i64(2)).ok()?;
            return Some(rat_expr(&k));
        }
    }
    None
}
