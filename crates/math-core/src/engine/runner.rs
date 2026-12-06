//! Per-method plan execution with rule/kernel backtracking.

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, MethodId, Opts, PhaseId, RuleId, Step,
    StepKind, Unsupported, VerifyFailure,
};
use crate::canon::canon;
use crate::rules::{CompiledRule, Pattern, RuleRegistry, eval_require, match_pattern};
use crate::verify::{VerificationContext, is_anchored_method, verify_step};

use super::classifier::Classification;
use super::runner_helpers::{guard_constraint, kernel_rule};
use super::{kernels, plan, steps_m1_m2};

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

struct State<'a> {
    classification: &'a Classification,
    method: MethodId,
    limit: usize,
    allow_complex: bool,
    current: Expr,
    domain: Domain,
    steps: Vec<Step>,
    answer: Option<Answer>,
    visited: BTreeSet<(Expr, Domain)>,
    last_failure: Option<(RuleId, VerifyFailure)>,
}

/// Runs one method against the classified problem.
/// # Errors
/// Returns [`RunError`] when the method exceeds its budget or fails.
pub(crate) fn run_method(
    registry: &RuleRegistry,
    method: MethodId,
    classification: &Classification,
    opts: &Opts,
) -> Result<MethodRun, RunError> {
    let chain = if method == MethodId::ArithmeticStandard {
        steps_m1_m2::arithmetic_chain(&classification.problem).map_err(RunError::Unsupported)?
    } else {
        Vec::new()
    };
    let current = if chain.is_empty() {
        canon(&classification.problem).map_err(RunError::Unsupported)?
    } else {
        classification.problem.clone()
    };
    let mut state = State {
        classification,
        method,
        limit: opts.max_steps(),
        allow_complex: opts.allow_complex(),
        current,
        domain: Domain::real(),
        steps: Vec::new(),
        answer: None,
        visited: BTreeSet::new(),
        last_failure: None,
    };
    state
        .visited
        .insert((state.current.clone(), state.domain.clone()));
    for spec in chain {
        let step = Step {
            rule: RuleId::new(spec.rule),
            before: state.current.clone(),
            after: spec.after,
            kind: Step::default_kind_for(&spec.obligation),
            obligation: spec.obligation,
            confidence: Confidence::Proved,
            args: spec.args,
            detail: None,
            substeps: Vec::new(),
        };
        if !state.try_commit(step, None, false, &[])? {
            break;
        }
    }
    let phases = plan::phases(method);
    for (index, phase) in phases.iter().enumerate() {
        let terminal = *phase == PhaseId::VerifyAnswer || index + 1 == phases.len();
        let committed = state.run_rule_phase(registry, *phase, terminal)?
            || state.run_kernel_phase(*phase, terminal)?;
        if state.answer.is_some() || (!committed && terminal) {
            break;
        }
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
impl State<'_> {
    fn final_error(&self) -> RunError {
        match &self.last_failure {
            Some((rule, failure)) => RunError::Verification {
                rule: rule.clone(),
                failure: failure.clone(),
            },
            None => RunError::Unsupported(Unsupported::OutOfScope("method_not_applicable")),
        }
    }
    fn run_rule_phase(
        &mut self,
        registry: &RuleRegistry,
        phase: PhaseId,
        terminal: bool,
    ) -> Result<bool, RunError> {
        let rules = registry.for_phase_method(phase, self.method);
        for rule in rules {
            if let Some(kernel_name) = rule.spec().kernel.as_deref() {
                let outcome = kernels::apply_named(
                    kernel_name,
                    rule.id(),
                    self.method,
                    &self.current,
                    &self.classification.problem,
                    self.classification.target.as_ref(),
                    &self.classification.target_vars,
                    self.allow_complex,
                )
                .map_err(RunError::Unsupported)?;
                let Some(outcome) = outcome else {
                    continue;
                };
                let step = Step {
                    rule: RuleId::new(rule.id()),
                    before: self.current.clone(),
                    after: outcome.step.after,
                    obligation: outcome.step.obligation,
                    confidence: Confidence::Proved,
                    args: outcome.step.args,
                    kind: outcome.step.kind,
                    detail: None,
                    substeps: Vec::new(),
                };
                let terminal = terminal || outcome.answer.is_some();
                if self.try_commit(step, outcome.answer, terminal, &outcome.guards)? {
                    return Ok(true);
                }
            }
            let Some(template_text) = rule.spec().rewrite.as_deref() else {
                continue;
            };
            let Ok(template) = Pattern::parse(template_text) else {
                continue;
            };
            let Some(pattern) = rule.pattern() else {
                continue;
            };
            if self.try_rule_bindings(rule, pattern, &template)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn try_rule_bindings(
        &mut self,
        rule: &CompiledRule,
        pattern: &Pattern,
        template: &Pattern,
    ) -> Result<bool, RunError> {
        let bindings = match_pattern(pattern, &self.current, self.classification.target.as_ref());
        for env in bindings {
            if !matches!(
                eval_require(&rule.spec().require, &env, &self.domain),
                Ok(true)
            ) {
                continue;
            }
            let Ok(raw) = template.instantiate(&env) else {
                continue;
            };
            let Ok(after) = canon(&raw) else {
                continue;
            };
            if after == self.current {
                continue;
            }
            let obligation = plan::rule_obligation(rule, &self.classification.kind, &env);
            let step = Step {
                rule: RuleId::new(rule.id()),
                before: self.current.clone(),
                after,
                kind: Step::default_kind_for(&obligation),
                obligation,
                confidence: Confidence::Proved,
                args: env.values().cloned().collect(),
                detail: None,
                substeps: Vec::new(),
            };
            let guards = rule
                .spec()
                .domain_add
                .iter()
                .filter_map(|text| guard_constraint(text, &env))
                .collect::<Vec<_>>();
            if self.try_commit(step, None, false, &guards)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn run_kernel_phase(&mut self, phase: PhaseId, terminal: bool) -> Result<bool, RunError> {
        let outcome = kernels::apply(
            phase,
            self.method,
            &self.current,
            &self.classification.problem,
            self.classification.target.as_ref(),
            &self.classification.target_vars,
            self.allow_complex,
        )
        .map_err(RunError::Unsupported)?;
        let Some(outcome) = outcome else {
            return Ok(false);
        };
        let kind = if phase == PhaseId::FinalCanonical
            && self.steps.is_empty()
            && outcome.step.after == self.current
            && outcome.answer.is_some()
        {
            StepKind::Conclusion
        } else {
            outcome.step.kind
        };
        let step = Step {
            rule: RuleId::new(kernel_rule(phase)),
            before: self.current.clone(),
            after: outcome.step.after,
            obligation: outcome.step.obligation,
            confidence: Confidence::Proved,
            args: outcome.step.args,
            kind,
            detail: None,
            substeps: Vec::new(),
        };
        self.try_commit(step, outcome.answer, terminal, &outcome.guards)
    }
    fn try_commit(
        &mut self,
        mut step: Step,
        answer: Option<Answer>,
        terminal: bool,
        guards: &[Constraint],
    ) -> Result<bool, RunError> {
        let mut next_domain = self.domain.clone();
        for guard in guards {
            next_domain.insert(guard.clone());
        }
        if self.method == MethodId::ComplexPolyRoots {
            next_domain.base_set = BaseSet::Complex;
        }
        let key = (step.after.clone(), next_domain.clone());
        if !terminal
            && (key == (self.current.clone(), self.domain.clone()) || self.visited.contains(&key))
        {
            return Ok(false);
        }
        if self.steps.len() >= self.limit {
            return Err(RunError::StepLimit {
                method: self.method,
                limit: self.limit,
            });
        }
        let check = |step: &Step| {
            let mut context = VerificationContext::new(
                &self.classification.problem,
                self.classification.target.as_ref(),
                &self.classification.target_vars,
                &next_domain,
                answer.as_ref(),
            );
            context.anchor_first_step = is_anchored_method(self.method);
            verify_step(&context, step, self.steps.len())
        };
        let mut report = check(&step);
        if report.failure == Some(VerifyFailure::FalseProvedDowngrade) {
            step.confidence = Confidence::Numeric;
            report = check(&step);
        }
        if let Some(failure) = report.failure {
            self.last_failure = Some((step.rule.clone(), failure));
            return Ok(false);
        }
        self.visited.insert(key);
        self.current = step.after.clone();
        self.domain = next_domain;
        self.steps.push(step);
        if answer.is_some() {
            self.answer = answer;
        }
        Ok(true)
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
    fn rule_obligation_tracks_quadratic_degree() {
        let registry = RuleRegistry::builtin().unwrap();
        let rule = registry.get("quad_standard_form").unwrap();
        let kind = super::super::classifier::ProblemKind::QuadraticEq {
            var: crate::ast::SymbolId::new("x"),
        };
        let env = std::collections::BTreeMap::new();
        assert_eq!(
            plan::rule_obligation(rule, &kind, &env),
            crate::ast::Obligation::EqAddSub
        );
    }
}
