//! Inline derivative evaluation preprocessing for v4.3.0.
//!
//! Expands embedded `eval_where(Deriv(body, x, order), x = a)` and bare
//! `Deriv(body, x, order)` inside equations, systems, and `set_builder`
//! expressions, then delegates to the verified solver pipeline (or exact
//! post-expansion linear/triangular fallbacks) and re-verifies end-to-end.

#![forbid(unsafe_code)]

#[path = "deriv_eval_v43_expand.rs"]
mod expand;
#[path = "deriv_eval_v43_sys.rs"]
mod sys;

use crate::ast::{
    Answer, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp, Report, RuleId, Solution,
    Step, StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::verify::verify;

pub(crate) use expand::{eval_closed_with_abs, has_any_deriv};

use super::eval_where_v43::collect_intrinsic_domain;
use expand::{expand_eval_where_deriv, expand_nodes, has_eval_where_deriv};

/// Attempts to expand embedded derivatives and solve `input`.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || opts.allow_complex()
        || !has_any_deriv(input)
        || matches!(input, Expr::Deriv { .. })
    {
        return Ok(None);
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    {
        return dispatch_func_call(input, name.as_str(), args, opts);
    }
    if matches!(input, Expr::Rel(..))
        && !has_eval_where_deriv(input)
        && input.free_symbols().len() == 1
    {
        return Ok(None);
    }
    match input {
        Expr::Rel(..) => solve_rel_with_derivs(input, opts),
        Expr::System(_) => solve_system_with_derivs(input, opts),
        _ => Ok(None),
    }
}

fn dispatch_func_call(
    input: &Expr,
    name: &str,
    args: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    match (name, args) {
        ("eval_where", [d, cond]) if matches!(d, Expr::Deriv { .. }) => {
            solve_standalone_eval_where_deriv(input, d, cond)
        }
        ("set_builder", [spec, cond]) => solve_set_builder(input, spec, cond, opts),
        _ => Ok(None),
    }
}

fn solve_standalone_eval_where_deriv(
    input: &Expr,
    deriv_node: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Deriv { order, .. } = deriv_node else {
        return Ok(None);
    };
    let Some(val) = expand_eval_where_deriv(deriv_node, cond)? else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_domain(input, &mut domain);
    collect_intrinsic_domain(&val, &mut domain);
    let step = Step::conclusion(
        RuleId::new("deriv_eval_terms"),
        input.clone(),
        val.clone(),
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    let method = if *order > 1 {
        MethodId::DerivHigherOrder
    } else {
        MethodId::DerivStandard
    };
    let solution = Solution {
        problem: input.clone(),
        method,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(val),
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn solve_rel_with_derivs(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let mut count = 0usize;
    let Some(expanded) = expand_nodes(input, 0, &mut count)? else {
        return Ok(None);
    };
    if count == 0 || has_any_deriv(&expanded) || crate::verify::is_no_op(input, &expanded) {
        return Ok(None);
    }
    let Ok((mut inner, _)) = super::api::solve_with_report(&expanded, opts) else {
        return Ok(None);
    };
    let expand_step = Step::transform(
        RuleId::new("deriv_eval_terms"),
        input.clone(),
        expanded,
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    inner.steps.insert(0, expand_step);
    inner.alternatives.clear();
    inner.alternative_eligible_count = 0;
    inner.problem = input.clone();
    collect_intrinsic_domain(input, &mut inner.domain);
    let report = verify(&inner);
    Ok(report.passed().then_some((inner, report)))
}

fn solve_system_with_derivs(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let mut count = 0usize;
    let Some(expanded) = expand_nodes(input, 0, &mut count)? else {
        return Ok(None);
    };
    if count == 0 || has_any_deriv(&expanded) || crate::verify::is_no_op(input, &expanded) {
        return Ok(None);
    }
    if let Ok((inner, _)) = super::api::solve_with_report(&expanded, opts)
        && let Some(wrapped) = wrap_with_subproof(input, &expanded, inner)
    {
        return Ok(Some(wrapped));
    }
    if let Expr::System(eqs) = &expanded {
        if let Some(res) = sys::try_solve_const_linear_2x2(input, &expanded, eqs)? {
            return Ok(Some(res));
        }
        if let Some(res) = sys::try_solve_triangular(input, &expanded, eqs)? {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

fn solve_set_builder(
    input: &Expr,
    spec: &Expr,
    cond: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, bounds)) = parse_set_builder_spec(spec) else {
        return Ok(None);
    };
    let mut count = 0usize;
    let Some(exp_cond) = expand_nodes(cond, 0, &mut count)? else {
        return Ok(None);
    };
    if count == 0 || has_any_deriv(&exp_cond) {
        return Ok(None);
    }
    let sub_prob = build_bounded_problem(exp_cond, bounds);
    if !matches!(sub_prob, Expr::Rel(..) | Expr::System(_)) {
        return Ok(None);
    }
    let sub_opts = Opts::new().with_target_var(var);
    let Ok((inner, _)) = super::api::solve_with_report(&sub_prob, &sub_opts)
        .or_else(|_| super::api::solve_with_report(&sub_prob, opts))
    else {
        return Ok(None);
    };
    Ok(wrap_with_subproof(input, &sub_prob, inner))
}

fn parse_set_builder_spec(spec: &Expr) -> Option<(SymbolId, Vec<Expr>)> {
    if let Expr::Symbol(sym) = spec {
        return Some((sym.clone(), Vec::new()));
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = spec
    else {
        return None;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return None;
    }
    let Expr::Symbol(var) = &args[0] else {
        return None;
    };
    let Expr::FuncCall {
        name: set_name,
        order: 0,
        args: set_args,
    } = &args[1]
    else {
        return None;
    };
    match (set_name.as_str(), set_args.as_slice()) {
        ("set_R", _) => Some((var.clone(), Vec::new())),
        ("interval_oo", [lo, hi]) => Some(interval_rels(var, lo, hi, RelOp::Gt, RelOp::Lt)),
        ("interval_cc", [lo, hi]) => Some(interval_rels(var, lo, hi, RelOp::Ge, RelOp::Le)),
        ("interval_co", [lo, hi]) => Some(interval_rels(var, lo, hi, RelOp::Ge, RelOp::Lt)),
        ("interval_oc", [lo, hi]) => Some(interval_rels(var, lo, hi, RelOp::Gt, RelOp::Le)),
        _ => None,
    }
}

fn interval_rels(
    var: &SymbolId,
    lo: &Expr,
    hi: &Expr,
    lo_op: RelOp,
    hi_op: RelOp,
) -> (SymbolId, Vec<Expr>) {
    let v = Expr::Symbol(var.clone());
    (
        var.clone(),
        vec![
            Expr::rel(lo_op, v.clone(), lo.clone()),
            Expr::rel(hi_op, v, hi.clone()),
        ],
    )
}

fn build_bounded_problem(cond: Expr, bounds: Vec<Expr>) -> Expr {
    if bounds.is_empty() {
        return cond;
    }
    let mut items = match cond {
        Expr::System(xs) => xs,
        other => vec![other],
    };
    items.extend(bounds);
    Expr::system(items)
}

fn wrap_with_subproof(
    input: &Expr,
    expanded: &Expr,
    inner: Solution,
) -> Option<(Solution, Report)> {
    if inner.confidence != Confidence::Proved || matches!(inner.answer, Answer::Conditional { .. })
    {
        return None;
    }
    let obligation = conclusion_obligation(&inner.answer)?;
    let after = match &inner.answer {
        Answer::Expr(v) => v.clone(),
        _ => expanded.clone(),
    };
    let mut domain = inner.domain.clone();
    collect_intrinsic_domain(input, &mut domain);
    let steps = build_subproof_steps(input, expanded, after, obligation, &inner);
    let solution = Solution {
        problem: input.clone(),
        method: inner.method,
        target_vars: inner.target_vars,
        steps,
        answer: inner.answer,
        alternatives: Vec::new(),
        domain,
        confidence: inner.confidence,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn build_subproof_steps(
    input: &Expr,
    expanded: &Expr,
    after: Expr,
    obligation: Obligation,
    inner: &Solution,
) -> Vec<Step> {
    let step0 = Step::transform(
        RuleId::new("deriv_eval_terms"),
        input.clone(),
        expanded.clone(),
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    let sub = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: expanded.clone(),
        method: inner.method,
        target_vars: inner.target_vars.clone(),
        domain: inner.domain.clone(),
        steps: inner.steps.clone(),
        answer: inner.answer.clone(),
        confidence: inner.confidence,
    };
    let step1 = Step::conclusion(
        RuleId::new("deriv_eval_terms"),
        expanded.clone(),
        after,
        obligation,
        inner.confidence,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(Box::new(sub)));
    vec![step0, step1]
}

fn conclusion_obligation(answer: &Answer) -> Option<Obligation> {
    Some(match answer {
        Answer::Expr(_) => Obligation::DerivativeCheck,
        Answer::RootSet { .. } => Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::PeriodicSet { .. } => Obligation::TrigEquationProof,
        Answer::PeriodicIntervalSet { .. } => Obligation::TrigInequalityProof,
        Answer::SystemSolution { .. } => Obligation::SystemSubstitution,
        Answer::SolutionTuples { .. } => Obligation::NonlinearSystemProof,
        _ => return None,
    })
}
