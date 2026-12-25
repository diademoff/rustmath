//! Per-method plan execution with rule/kernel backtracking.

use std::collections::{BTreeMap, BTreeSet};

use super::classifier::Classification;
use super::runner_commit::SolveBudget;
use super::steps_m1_m2;
use crate::ast::{
    Answer, CalcKind, Confidence, Domain, Expr, MethodId, Opts, RuleId, Step, StepDetail, SymbolId,
    Unsupported, VerifyFailure,
};
use crate::canon::canon;

/// A completely executed and per-step verified method.
#[derive(Clone, Debug)]
pub(crate) struct MethodRun {
    pub(crate) method: MethodId,
    pub(crate) steps: Vec<Step>,
    pub(crate) answer: Answer,
    pub(crate) domain: Domain,
}

/// Why one method could not produce a verified result.
#[derive(Clone, Debug)]
pub(crate) enum RunError {
    /// A candidate step failed the independent verifier.
    Verification {
        rule: RuleId,
        failure: VerifyFailure,
    },
    /// The per-method step budget was exhausted.
    StepLimit { method: MethodId, limit: usize },
    /// A kernel or canonicalization error.
    Unsupported(Unsupported),
}

pub(crate) struct State<'a> {
    pub(crate) classification: &'a Classification,
    pub(crate) method: MethodId,
    pub(crate) budget: SolveBudget,
    pub(crate) allow_complex: bool,
    pub(crate) current: Expr,
    pub(crate) domain: Domain,
    pub(crate) steps: Vec<Step>,
    pub(crate) answer: Option<Answer>,
    pub(crate) visited: BTreeSet<(Expr, Domain)>,
    pub(crate) last_failure: Option<(RuleId, VerifyFailure)>,
    pub(crate) prior_bindings: BTreeMap<SymbolId, Expr>,
}

pub(crate) fn is_textbook_method(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::ArithmeticStandard | MethodId::LinearStandard
    ) || super::m1_quad::is_quadratic(method)
        || is_m2_textbook(method)
        || is_m3_textbook(method)
        || is_m4_textbook(method)
}

/// M4 methods that follow textbook rewrites and must anchor on the problem.
pub(crate) fn is_m4_textbook(method: MethodId) -> bool {
    matches!(method, MethodId::OdeFirstOrder | MethodId::OdeSecondOrder)
        || method == MethodId::OdeSystem
        || matches!(
            method,
            MethodId::LaplaceTransform | MethodId::InverseLaplace
        )
        || super::classify_m4::is_matrix_method(method)
        || super::m4_dispatch_complex_comb::phases(method).is_some()
        || super::series::phases(method).is_some()
        || super::conics::phases(method).is_some()
        || super::functions::phases(method).is_some()
}

/// M3 calculus methods follow textbook rewrites, so they must not restate
/// canonicalized inputs as no-op first steps.
pub(crate) fn is_m3_textbook(method: MethodId) -> bool {
    method.is_integral()
        || matches!(
            method,
            MethodId::TrigStandard
                | MethodId::TrigEquation
                | MethodId::TrigInequality
                | MethodId::DerivStandard
                | MethodId::DerivImplicit
                | MethodId::DerivHigherOrder
                | MethodId::TaylorExpand
                | MethodId::LimitDirect
                | MethodId::LimitAlgebraic
                | MethodId::LimitLHopital
                | MethodId::LimitTaylor
        )
}

/// M2 equation, expression and inequality methods follow additive textbook
/// rewrites and must not contain visual no-ops or teleports.
pub(crate) fn is_m2_textbook(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::PolyStandard
            | MethodId::PolyFactoring
            | MethodId::RationalStandard
            | MethodId::PowersLogsStandard
            | MethodId::HigherPolyRationalRoots
            | MethodId::RationalEqStandard
            | MethodId::RadicalEqIsolateSquare
            | MethodId::ExponentialEqStandard
            | MethodId::LogarithmicEqStandard
            | MethodId::AbsoluteEqSplit
            | MethodId::ParametricStandard
            | MethodId::InequalityLinear
            | MethodId::InequalitySignChart
            | MethodId::InequalityParametric
            | MethodId::InequalitySystem
            | MethodId::SystemParametric
            | MethodId::SystemGaussian
            | MethodId::SystemSubstitution
            | MethodId::SystemElimination
            | MethodId::SystemCramer
            | MethodId::SystemMatrixInverse
            | MethodId::SystemNonlinear
    )
}

/// Integral and ODE methods start from the exact classified problem so the
/// anchored first step matches the original node without algebraic rewrites.
fn exact_start(method: MethodId, problem: &Expr) -> bool {
    method.is_integral()
        || is_m4_textbook(method)
        || method == MethodId::TaylorExpand
        || method == MethodId::InequalityTranscendental
        || method == MethodId::InequalityAbsSplit
        || (matches!(problem, Expr::Limit { .. }) && super::complex::contains_complex(problem))
}

/// M2 expressions start from the canonical form; equations and power/root
/// evaluations keep flat sums so stepwise reductions stay visible.
fn flatten_start(method: MethodId, problem: &Expr) -> bool {
    if method == MethodId::PowersLogsStandard
        && (problem.free_symbols().is_empty()
            || super::classify_helpers::contains_powers_logs(problem))
    {
        return true;
    }
    is_textbook_method(method)
        && !matches!(
            method,
            MethodId::PolyStandard
                | MethodId::PolyFactoring
                | MethodId::RationalStandard
                | MethodId::PowersLogsStandard
                | MethodId::IntegralTable
                | MethodId::IntegralSubstitution
                | MethodId::IntegralByParts
                | MethodId::IntegralPartialFractions
                | MethodId::IntegralDefinite
                | MethodId::IntegralImproper
                | MethodId::AreaSplitZeros
        )
}

/// Runs one method against the classified problem.
/// # Errors
/// Returns [`RunError`] when the method exceeds its budget or fails.
pub(crate) fn run_method(
    registry: &crate::rules::RuleRegistry,
    method: MethodId,
    classification: &Classification,
    opts: &Opts,
) -> Result<MethodRun, RunError> {
    let chain = if method == MethodId::ArithmeticStandard {
        steps_m1_m2::arithmetic_chain(&classification.problem).map_err(RunError::Unsupported)?
    } else if steps_m1_m2::has_mixed_zero_denominator(&classification.problem) {
        return Err(RunError::Unsupported(Unsupported::OutOfScope(
            "division_by_zero",
        )));
    } else {
        let mut steps: Vec<_> = steps_m1_m2::expand_mixed_step(&classification.problem)
            .into_iter()
            .collect();
        let mut cur = steps
            .last()
            .map_or_else(|| classification.problem.clone(), |step| step.after.clone());
        while let Some(step) = super::m1_number_theory::percent_step(&cur) {
            cur = step.after.clone();
            steps.push(step);
        }
        steps
    };
    let current = if exact_start(method, &classification.problem) {
        classification.problem.clone()
    } else if flatten_start(method, &classification.problem) {
        flatten_assoc(&classification.problem)
    } else {
        canon(&classification.problem).map_err(RunError::Unsupported)?
    };
    let mut state = State {
        classification,
        method,
        budget: SolveBudget::new(opts.max_steps()),
        allow_complex: opts.allow_complex(),
        current,
        domain: Domain::real(),
        steps: Vec::new(),
        answer: None,
        visited: BTreeSet::new(),
        last_failure: None,
        prior_bindings: BTreeMap::new(),
    };
    state
        .visited
        .insert((state.current.clone(), state.domain.clone()));
    commit_chain(&mut state, chain)?;
    run_phases(&mut state, registry, method)?;
    if method == MethodId::ArithmeticStandard && state.answer.is_none() && !state.steps.is_empty() {
        let value = canon(&state.current).unwrap_or_else(|_| state.current.clone());
        state.answer = Some(Answer::Expr(value));
    }
    let answer = match state.answer {
        Some(answer) => answer,
        None => return Err(state.final_error()),
    };
    Ok(MethodRun {
        method,
        steps: state.steps,
        answer,
        domain: state.domain,
    })
}

fn commit_chain(state: &mut State<'_>, chain: Vec<steps_m1_m2::ChainStep>) -> Result<(), RunError> {
    for spec in chain {
        let step = Step {
            rule: RuleId::new(spec.rule),
            before: state.current.clone(),
            after: spec.after,
            kind: spec.kind,
            obligation: spec.obligation,
            confidence: Confidence::Proved,
            args: spec.args,
            detail: spec.detail,
            substeps: Vec::new(),
        };
        let terminal = spec.answer.is_some();
        if !state.try_commit(step, spec.answer, terminal, &[])? {
            break;
        }
    }
    Ok(())
}

fn run_phases(
    state: &mut State<'_>,
    registry: &crate::rules::RuleRegistry,
    method: MethodId,
) -> Result<(), RunError> {
    if method == MethodId::AbsoluteEqSplit
        && let Some(var) = state.classification.target.as_ref()
        && let Some(out) =
            super::ineq_chart::solve(&state.current, &state.classification.problem, var)
        && state.commit_outcome(RuleId::new("abs_eq_split_cases"), out, true)?
    {
        return Ok(());
    }
    if let Some(var) = state.classification.target.as_ref()
        && let Some(out) =
            super::equation_coordinates::solve(&state.classification.problem, var, method)
        && state.commit_outcome(RuleId::new("kernel_filter_domain_roots"), out, true)?
    {
        return Ok(());
    }
    let phases = super::plan::phases(method);
    for (index, phase) in phases.iter().enumerate() {
        if state.answer.is_some() {
            break;
        }
        let terminal = *phase == crate::ast::PhaseId::VerifyAnswer || index + 1 == phases.len();
        let committed = if method == MethodId::LinearStandard {
            state.run_linear_phase(*phase, terminal)?
        } else if super::m1_quad::is_quadratic(method) {
            state.run_quad_phase(*phase, terminal)?
        } else {
            state.run_rule_phase(registry, *phase, terminal)?
                || state.run_kernel_phase(*phase, terminal)?
        };
        if state.answer.is_some() || (!committed && terminal) {
            break;
        }
    }
    Ok(())
}

/// Flattens nested sums and products without distributing or reordering.
#[must_use]
pub(crate) fn flatten_assoc(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(items) => Expr::add(flatten_items(items, true)),
        Expr::Mul(items) => Expr::mul(flatten_items(items, false)),
        Expr::Pow(base, exponent) => Expr::pow(flatten_assoc(base), flatten_assoc(exponent)),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(flatten_assoc).collect()),
        Expr::Rel(op, left, right) => Expr::rel(*op, flatten_assoc(left), flatten_assoc(right)),
        Expr::System(items) => Expr::system(items.iter().map(flatten_assoc).collect::<Vec<_>>()),
        Expr::Deriv { body, var, order } => Expr::deriv(flatten_assoc(body), var.clone(), *order),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => Expr::limit(flatten_assoc(body), var.clone(), flatten_assoc(point), *dir),
        Expr::Integral { body, var, bounds } => Expr::integral(
            flatten_assoc(body),
            var.clone(),
            bounds
                .as_ref()
                .map(|(lower, upper)| (flatten_assoc(lower), flatten_assoc(upper))),
        ),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => Expr::eval_bar(
            flatten_assoc(body),
            var.clone(),
            flatten_assoc(lower),
            flatten_assoc(upper),
        ),
        other => other.clone(),
    }
}

fn flatten_items(items: &[Expr], sums: bool) -> Vec<Expr> {
    let mut flat = Vec::new();
    for item in items {
        match (sums, item) {
            (true, Expr::Add(children)) => flat.extend(flatten_items(children, true)),
            (false, Expr::Mul(children)) => flat.extend(flatten_items(children, false)),
            _ => flat.push(flatten_assoc(item)),
        }
    }
    flat
}

impl State<'_> {
    pub(crate) fn final_error(&self) -> RunError {
        match &self.last_failure {
            Some((rule, failure)) => RunError::Verification {
                rule: rule.clone(),
                failure: failure.clone(),
            },
            None => {
                RunError::Unsupported(crate::ast::Unsupported::OutOfScope("method_not_applicable"))
            }
        }
    }
    pub(crate) fn collect_bindings(step: &Step, bindings: &mut BTreeMap<SymbolId, Expr>) {
        if let Some(StepDetail::Calculations(lines)) = &step.detail {
            for line in lines {
                if !matches!(line.kind, CalcKind::Assign { .. }) {
                    continue;
                }
                if let (Some(Expr::Symbol(sym)), Some(value)) = (&line.lhs, line.chain.last()) {
                    bindings.entry(sym.clone()).or_insert_with(|| value.clone());
                }
            }
        }
        if let Some(StepDetail::SubProof(proof)) = &step.detail
            && proof.confidence == Confidence::Proved
            && matches!(
                proof.role,
                crate::ast::SubProofRole::ReducedEquation
                    | crate::ast::SubProofRole::SystemEliminated
            )
        {
            bindings
                .entry(SymbolId::new("__subproof_verified"))
                .or_insert_with(|| proof.problem.clone());
        }
        for substep in &step.substeps {
            Self::collect_bindings(substep, bindings);
        }
    }
}
#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    #[test]
    fn visited_set_detects_cycles() {
        let mut visited = BTreeSet::new();
        let state = (Expr::int(1), Domain::real());
        visited.insert(state.clone());
        assert!(visited.contains(&state) && !visited.contains(&(Expr::int(2), Domain::real())));
    }
    #[test]
    fn flatten_assoc_keeps_parentheses() {
        let inner = Expr::add(vec![Expr::sym("x"), Expr::int(5)]);
        let product = Expr::mul(vec![Expr::int(3), inner]);
        assert_eq!(flatten_assoc(&product), product);
        let nested = Expr::add(vec![
            Expr::int(1),
            Expr::add(vec![Expr::int(2), Expr::int(3)]),
        ]);
        assert_eq!(
            flatten_assoc(&nested),
            Expr::add(vec![Expr::int(1), Expr::int(2), Expr::int(3)])
        );
    }
}
