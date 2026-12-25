//! General same-base logarithmic equation reducer (delegating the exponentiated
//! equation to `api::solve_inner` and filtering candidates against all original
//! domain guards with full end-to-end TCB verification).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, InjectiveKind,
    Obligation, Opts, Report, Root, RuleId, Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::verify::verify;

use super::log_eq_reduce_parse::{contains_log, reduce_log_equation};

fn guard_holds_at(guard: &Constraint, var: &SymbolId, root: &Expr) -> Option<bool> {
    let point = QuadSurd::try_from_expr(root).ok()??;
    let (expr, kind) = match guard {
        Constraint::NonZero(e) => (e, 0u8),
        Constraint::NonNegative(e) => (e, 1u8),
        Constraint::Positive(e) => (e, 2u8),
        Constraint::Negative(e) => (e, 3u8),
        Constraint::Zero(e) => (e, 4u8),
    };
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && matches!(kind, 0..=2)
    {
        let inner = match kind {
            1 => Constraint::NonNegative(args[0].clone()),
            _ => Constraint::Positive(args[0].clone()),
        };
        return guard_holds_at(&inner, var, root);
    }
    let sign = if let Some(val) = crate::verify::eval_at_point(expr, var, &point) {
        val.sign_real().ok()?
    } else {
        let sub = crate::verify::domain_check_substitute(expr, var, root);
        crate::verify::exact_log_sum_sign(&sub)?
    };
    Some(match kind {
        0 => sign != Ordering::Equal,
        1 => sign != Ordering::Less,
        2 => sign == Ordering::Greater,
        3 => sign == Ordering::Less,
        _ => sign == Ordering::Equal,
    })
}

fn filter_candidates(
    candidates: Vec<Root>,
    mut discarded: Vec<Expr>,
    guards: &[Constraint],
    var: &SymbolId,
) -> Option<(Vec<Root>, Vec<Expr>)> {
    let mut kept = Vec::new();
    for root in candidates {
        let (mut any_false, mut any_unknown) = (false, false);
        for g in guards {
            match guard_holds_at(g, var, &root.expr) {
                Some(true) => {}
                Some(false) => {
                    any_false = true;
                    break;
                }
                None => any_unknown = true,
            }
        }
        if any_false {
            if !discarded.contains(&root.expr) {
                discarded.push(root.expr);
            }
        } else if any_unknown {
            return None;
        } else {
            kept.push(root);
        }
    }
    Some((kept, discarded))
}

fn make_step(
    rule: &str,
    before: Expr,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    kind: StepKind,
) -> Step {
    Step {
        rule: RuleId::new(rule),
        before,
        after,
        obligation,
        confidence: Confidence::Proved,
        args,
        kind,
        detail: None,
        substeps: Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_solution(
    input: &Expr,
    reduced: &Expr,
    var: SymbolId,
    inner: Solution,
    guards: Vec<Constraint>,
    kept: Vec<Root>,
    discarded: Vec<Expr>,
    completeness: Completeness,
) -> Solution {
    let mut steps = Vec::with_capacity(inner.steps.len() + 1);
    steps.push(make_step(
        "log_eq_exponentiate",
        input.clone(),
        reduced.clone(),
        Obligation::ApplyInjective {
            kind: InjectiveKind::LogSameBase,
        },
        Vec::new(),
        StepKind::Transform,
    ));
    steps.extend(
        inner
            .steps
            .into_iter()
            .filter(|s| s.kind == StepKind::Transform),
    );
    let last_expr = steps
        .last()
        .map_or_else(|| reduced.clone(), |s| s.after.clone());
    let (answer, final_obligation) = if kept.is_empty() {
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
    steps.push(make_step(
        "kernel_filter_domain_roots",
        last_expr.clone(),
        last_expr,
        final_obligation,
        discarded,
        StepKind::Conclusion,
    ));
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    domain.constraints.extend(inner.domain.constraints);
    Solution {
        problem: input.clone(),
        method: crate::ast::MethodId::LogarithmicEqStandard,
        steps,
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 0,
        target_vars: vec![var],
    }
}

fn solve_reduced(reduced: &Expr, opts: &Opts) -> Result<Option<Solution>, Unsupported> {
    if let Ok((sol, _)) = super::api::solve_inner(reduced, opts) {
        return Ok(Some(sol));
    }
    if let Some((sol, _)) = super::exp_subst_eq::try_solve(reduced, opts)? {
        return Ok(Some(sol));
    }
    if let Some((sol, _)) = super::log_power_eq::try_solve(reduced, opts)? {
        return Ok(Some(sol));
    }
    if let Some((sol, _)) = super::exp_log_ext::try_solve(reduced, opts)? {
        return Ok(Some(sol));
    }
    Ok(super::quad_surd_eq::try_solve(reduced, opts)?.map(|(s, _)| s))
}

/// Fallback solver for general same-base / quotient logarithmic equations whose
/// exponentiated form requires rational, radical, abs, or higher-degree solving.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() || !contains_log(input) {
        return Ok(None);
    }
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if let Some(t) = opts.target_var()
        && *t != var
    {
        return Ok(None);
    }
    let Some((reduced, guards)) = reduce_log_equation(input, &var) else {
        return Ok(None);
    };
    let Some(inner) = solve_reduced(&reduced, opts)? else {
        return Ok(None);
    };
    let (candidates, inner_discarded, inner_comp) = match &inner.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let mut disc = Vec::new();
            for s in &inner.steps {
                if let Obligation::DomainFilter { discarded } = &s.obligation {
                    disc.extend(discarded.iter().cloned());
                }
            }
            (roots.clone(), disc, *completeness)
        }
        Answer::NoSolution { .. } => (Vec::new(), Vec::new(), Completeness::Complete),
        _ => return Ok(None),
    };
    let Some((kept, discarded)) = filter_candidates(candidates, inner_discarded, &guards, &var)
    else {
        return Ok(None);
    };
    let solution = build_solution(
        input, &reduced, var, inner, guards, kept, discarded, inner_comp,
    );
    let report = verify(&solution);
    if !report.passed() {
        return Ok(None);
    }
    Ok(Some((solution, report)))
}
