//! Extended exponential-logarithmic reductions: exp-log cancellation (including
//! fractional/root variable bases), constant- and variable-base log lifting, and
//! delegation to `log_atom_subst`.
#![forbid(unsafe_code)]

#[path = "exp_log_ext_helpers.rs"]
mod helpers;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, InjectiveKind, MethodId,
    Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::verify;

pub(super) use self::helpers::{
    base_log_ratio, collect_input_guards, gcd_i64, lcm_i64, push_unique, strip_var_power,
};
use self::helpers::{rewrite_exp_log, strip_power_rec};
use super::exp_subst_common::eval_const_rat;
pub(super) use super::log_eq_ext::normalized_log_parts as log_parts;

fn symbolic_guard_violated(domain: &Domain, var: &SymbolId, root: &Expr) -> bool {
    use core::cmp::Ordering::{Equal, Greater, Less};
    domain.constraints.iter().any(|c| {
        let (arg, k) = match c {
            Constraint::NonZero(e) => (e, 0u8),
            Constraint::NonNegative(e) => (e, 1u8),
            Constraint::Positive(e) => (e, 2u8),
            Constraint::Negative(e) => (e, 3u8),
            Constraint::Zero(e) => (e, 4u8),
        };
        if !arg.free_symbols().contains(var) {
            return false;
        }
        let sub = crate::verify::domain_check_substitute(arg, var, root);
        let Some(s) = crate::verify::constant_expr_surd(&sub).and_then(|v| v.sign_real().ok())
        else {
            return false;
        };
        !matches!(
            (k, s),
            (0, Less | Greater) | (1, Equal | Greater) | (2, Greater) | (3, Less) | (4, Equal)
        )
    })
}

pub(super) fn filter_candidates(
    candidates: Vec<Root>,
    mut discarded: Vec<Expr>,
    domain: &Domain,
    input: &Expr,
    var: &SymbolId,
) -> (Vec<Root>, Vec<Expr>) {
    let mut kept = Vec::new();
    for root in candidates {
        let bad = match QuadSurd::try_from_expr(&root.expr).ok().flatten() {
            Some(pt) => crate::verify::violated_constraint(domain, input, var, &pt).is_some(),
            None => symbolic_guard_violated(domain, var, &root.expr),
        };
        if !bad {
            if !kept.iter().any(|p: &Root| p.expr == root.expr) {
                kept.push(root);
            }
        } else if !discarded.contains(&root.expr) {
            discarded.push(root.expr);
        }
    }
    (kept, discarded)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_verified(
    input: &Expr,
    var: SymbolId,
    mut steps: Vec<Step>,
    last: Expr,
    domain: Domain,
    kept: Vec<Root>,
    discarded: Vec<Expr>,
    completeness: Completeness,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let (answer, ob) = if kept.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            Answer::RootSet {
                roots: kept,
                completeness,
            },
            Obligation::DomainFilter {
                discarded: discarded.clone(),
            },
        )
    };
    steps.push(Step::conclusion(
        RuleId::new("kernel_filter_domain_roots"),
        last.clone(),
        last,
        ob,
        Confidence::Proved,
        discarded,
    ));
    let sol = Solution {
        problem: input.clone(),
        method,
        steps,
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 0,
        target_vars: vec![var],
    };
    let rep = verify(&sol);
    rep.passed().then_some((sol, rep))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn wrap_reduced_solution(
    input: &Expr,
    reduced: Expr,
    var: SymbolId,
    inner: Solution,
    guards: Vec<Constraint>,
    rule: &str,
    injective: InjectiveKind,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let (cands, inner_disc, comp) = match &inner.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => (
            roots.clone(),
            inner
                .steps
                .iter()
                .filter_map(|s| match &s.obligation {
                    Obligation::DomainFilter { discarded } => Some(discarded.iter().cloned()),
                    _ => None,
                })
                .flatten()
                .collect(),
            *completeness,
        ),
        Answer::NoSolution { .. } => (Vec::new(), Vec::new(), Completeness::Complete),
        _ => return None,
    };
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    domain.constraints.extend(inner.domain.constraints);
    let (kept, disc) = filter_candidates(cands, inner_disc, &domain, input, &var);
    let mut steps = Vec::with_capacity(inner.steps.len() + 2);
    steps.push(Step::transform(
        RuleId::new(rule),
        input.clone(),
        reduced.clone(),
        Obligation::ApplyInjective { kind: injective },
        Confidence::Proved,
        Vec::new(),
    ));
    steps.extend(
        inner
            .steps
            .into_iter()
            .filter(|s| s.kind == StepKind::Transform),
    );
    let last = steps.last().map_or_else(|| reduced, |s| s.after.clone());
    finish_verified(input, var, steps, last, domain, kept, disc, comp, method)
}

fn try_exp_log_cancel(input: &Expr, var: &SymbolId, opts: &Opts) -> Option<(Solution, Report)> {
    let (mut guards, mut changed) = (Vec::new(), false);
    collect_input_guards(input, var, &mut guards);
    let simplified = rewrite_exp_log(input, var, &mut guards, &mut changed);
    if !changed || simplified == *input {
        return None;
    }
    let (inner, _) = super::api::solve_with_report(&simplified, opts).ok()?;
    wrap_reduced_solution(
        input,
        simplified,
        var.clone(),
        inner,
        guards,
        "exp_eq_same_base",
        InjectiveKind::ExpSameBase,
        MethodId::ExponentialEqStandard,
    )
}

fn build_var_lift_eq(u: &Expr, a_exp: &Rat, v: &Expr, b_exp: &Rat, c: &Rat) -> Option<Expr> {
    if c.is_zero() {
        return Some(Expr::rel(RelOp::Eq, u.clone(), Expr::int(1)));
    }
    let r2 = b_exp.checked_mul(c).ok()?;
    let scale = Rat::from_i64(lcm_i64(a_exp.denom().to_i64()?, r2.denom().to_i64()?)?);
    let (m0, n0) = (
        a_exp.checked_mul(&scale).ok()?.numer().to_i64()?,
        r2.checked_mul(&scale).ok()?.numer().to_i64()?,
    );
    let g = gcd_i64(m0, n0).max(1);
    let (m, n) = (m0 / g, n0 / g);
    if !(1..=6).contains(&m) || n == 0 || n.abs() > 6 {
        return None;
    }
    let up = if m == 1 {
        u.clone()
    } else {
        Expr::pow(u.clone(), Expr::int(m))
    };
    let vp = if n.abs() == 1 {
        v.clone()
    } else {
        Expr::pow(v.clone(), Expr::int(n.abs()))
    };
    Some(if n > 0 {
        Expr::rel(RelOp::Eq, up, vp)
    } else {
        Expr::rel(RelOp::Eq, Expr::mul(vec![up, vp]), Expr::int(1))
    })
}

fn try_log_lift_pair(
    input: &Expr,
    log_side: &Expr,
    other: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let (arg, base) = log_parts(log_side)?;
    let mut guards = Vec::new();
    collect_input_guards(input, var, &mut guards);
    let lifted = if base.free_symbols().contains(var) {
        let c = eval_const_rat(other)?;
        if !c.denom().to_i64().is_some_and(|d| (1..=4).contains(&d))
            || c.numer().abs().to_i64().is_none_or(|n| n > 8)
        {
            return None;
        }
        let ((u, ae), (v, be)) = (
            strip_power_rec(arg, true, 0),
            strip_power_rec(&base, true, 0),
        );
        if !u.free_symbols().contains(var) && !eval_const_rat(&u).is_some_and(|r| r.is_positive()) {
            return None;
        }
        if u.free_symbols().contains(var) {
            push_unique(&mut guards, Constraint::positive(u.clone()));
        }
        if v.free_symbols().contains(var) {
            push_unique(&mut guards, Constraint::positive(v.clone()));
            push_unique(
                &mut guards,
                Constraint::non_zero(Expr::add(vec![v.clone(), Expr::int(-1)])),
            );
        }
        build_var_lift_eq(&u, &ae, &v, &be, &c)?
    } else {
        if !arg.free_symbols().contains(var)
            || log_parts(other).is_some()
            || super::log_atom_subst::find_innermost_var_log(other, var).is_some()
        {
            return None;
        }
        Expr::rel(RelOp::Eq, arg.clone(), Expr::pow(base, other.clone()))
    };
    let (inner, _) = super::api::solve_with_report(&lifted, opts).ok()?;
    wrap_reduced_solution(
        input,
        lifted,
        var.clone(),
        inner,
        guards,
        "log_eq_exponentiate",
        InjectiveKind::LogLift,
        MethodId::LogarithmicEqStandard,
    )
}

/// Fallback solver for exponential-log cancellation, variable-base lifting,
/// cross-exp-log, commensurate-base logs, and single-log-atom equations.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return Ok(None);
    };
    let syms = input.free_symbols();
    let Some(var) = (!opts.allow_complex() && syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()
    else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| *t != var) {
        return Ok(None);
    }
    Ok(try_exp_log_cancel(input, &var, opts)
        .or_else(|| super::log_atom_subst::try_cross_exp_log_eq(input, &var, opts))
        .or_else(|| try_log_lift_pair(input, left, right, &var, opts))
        .or_else(|| try_log_lift_pair(input, right, left, &var, opts))
        .or_else(|| super::log_atom_subst::try_commensurate_log_eq(input, &var, opts))
        .or_else(|| super::log_atom_subst::try_single_log_atom(input, &var, opts)))
}
