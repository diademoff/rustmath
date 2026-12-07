//! Step commitment, rule retries, budgets and effective confidence.

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, MethodId, PhaseId, RuleId, Step,
    StepDetail, StepKind, VerifyFailure,
};
use crate::verify::{VerificationContext, is_anchored_method, verify_step};

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_linear;
use super::m1_quad;
use super::runner::{RunError, State, is_textbook_method};
use super::runner_helpers::kernel_rule;

/// Per-run step budget and remaining nested proof allowance.
pub(crate) struct SolveBudget {
    pub(crate) max_steps: usize,
    pub(crate) remaining_subproof_steps: usize,
}

impl SolveBudget {
    pub(crate) fn new(max_steps: usize) -> Self {
        Self {
            max_steps,
            remaining_subproof_steps: max_steps,
        }
    }

    pub(crate) fn charge(&mut self, count: usize) {
        self.remaining_subproof_steps = self.remaining_subproof_steps.saturating_sub(count);
    }
}

/// State captured before a multi-step chain so a failed step can roll back
/// every earlier commit instead of leaving a partial solution.
struct CommitSnapshot {
    current: Expr,
    domain: Domain,
    answer: Option<Answer>,
    steps_len: usize,
    visited: std::collections::BTreeSet<(Expr, Domain)>,
    prior_bindings: std::collections::BTreeMap<crate::ast::SymbolId, Expr>,
    remaining_subproof_steps: usize,
}

impl CommitSnapshot {
    fn capture(state: &State<'_>) -> Self {
        Self {
            current: state.current.clone(),
            domain: state.domain.clone(),
            answer: state.answer.clone(),
            steps_len: state.steps.len(),
            visited: state.visited.clone(),
            prior_bindings: state.prior_bindings.clone(),
            remaining_subproof_steps: state.budget.remaining_subproof_steps,
        }
    }

    fn restore(self, state: &mut State<'_>) {
        state.current = self.current;
        state.domain = self.domain;
        state.answer = self.answer;
        state.steps.truncate(self.steps_len);
        state.visited = self.visited;
        state.prior_bindings = self.prior_bindings;
        state.budget.remaining_subproof_steps = self.remaining_subproof_steps;
    }
}

impl State<'_> {
    pub(crate) fn run_linear_phase(
        &mut self,
        phase: PhaseId,
        terminal: bool,
    ) -> Result<bool, RunError> {
        let outcome = m1_linear::phase(phase, &self.current, self.classification.target.as_ref())
            .map_err(RunError::Unsupported)?;
        let Some(outcome) = outcome else {
            return Ok(false);
        };
        self.commit_outcome(RuleId::new(kernel_rule(phase)), outcome, terminal)
    }

    pub(crate) fn run_quad_phase(
        &mut self,
        phase: PhaseId,
        terminal: bool,
    ) -> Result<bool, RunError> {
        let outcome = m1_quad::phase(
            phase,
            self.method,
            &self.current,
            &self.classification.problem,
            self.classification.target.as_ref(),
        )
        .map_err(RunError::Unsupported)?;
        let Some(outcome) = outcome else {
            return Ok(false);
        };
        self.commit_outcome(RuleId::new(kernel_rule(phase)), outcome, terminal)
    }

    pub(crate) fn commit_outcome(
        &mut self,
        rule: RuleId,
        mut outcome: KernelOutcome,
        terminal: bool,
    ) -> Result<bool, RunError> {
        let answer = outcome.answer.take();
        let guards = outcome.guards;
        let terminal_main = terminal || answer.is_some();
        if outcome.extra_steps.is_empty() {
            let step = self.build_step(outcome.step, rule);
            return self.try_commit(step, answer, terminal_main, &guards);
        }
        let snapshot = CommitSnapshot::capture(self);
        let step = self.build_step(outcome.step, rule.clone());
        if !self.try_commit(step, None, false, &guards)? {
            snapshot.restore(self);
            return Ok(false);
        }
        let last_index = outcome.extra_steps.len();
        for (index, (rule_name, mut extra)) in outcome.extra_steps.into_iter().enumerate() {
            let last = index + 1 == last_index;
            if let Some(name) = rule_name {
                extra.rule = Some(name);
            }
            let step = self.build_step(extra, rule.clone());
            let step_answer = if last { answer.clone() } else { None };
            let is_terminal = last && terminal_main;
            if !self.try_commit(step, step_answer, is_terminal, &[])? {
                snapshot.restore(self);
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn build_step(&self, kernel: KernelStep, fallback: RuleId) -> Step {
        let rule = kernel.rule.map(RuleId::new).unwrap_or(fallback);
        Step {
            rule,
            before: self.current.clone(),
            after: kernel.after,
            kind: kernel.kind,
            obligation: kernel.obligation,
            confidence: Confidence::Proved,
            args: kernel.args,
            detail: kernel.detail,
            substeps: kernel.substeps,
        }
    }

    fn rejects_noop(&self, step: &Step) -> bool {
        is_textbook_method(self.method)
            && step.kind == StepKind::Transform
            && (step.before == step.after
                || crate::display_ast::expr_to_display(&step.before)
                    == crate::display_ast::expr_to_display(&step.after))
    }

    pub(crate) fn try_commit(
        &mut self,
        mut step: Step,
        answer: Option<Answer>,
        terminal: bool,
        guards: &[Constraint],
    ) -> Result<bool, RunError> {
        if self.rejects_noop(&step) {
            return Ok(false);
        }
        let mut next_domain = self.domain.clone();
        for guard in guards {
            next_domain.insert(guard.clone());
        }
        if self.method == MethodId::ComplexPolyRoots {
            next_domain.base_set = BaseSet::Complex;
        }
        let key = (step.after.clone(), next_domain.clone());
        let same =
            key == (self.current.clone(), self.domain.clone()) || self.visited.contains(&key);
        let detailed_conclusion = step.kind == StepKind::Conclusion
            && step.detail.is_some()
            && step.after == self.current;
        if !terminal && same && !detailed_conclusion {
            return Ok(false);
        }
        if self.steps.len() >= self.budget.max_steps
            || step.substeps.len() > self.budget.remaining_subproof_steps
        {
            return Err(RunError::StepLimit {
                method: self.method,
                limit: self.budget.max_steps,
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
            context.prior_bindings = self.prior_bindings.clone();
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
        self.budget.charge(step.substeps.len());
        State::collect_bindings(&step, &mut self.prior_bindings);
        self.steps.push(step);
        if answer.is_some() {
            self.answer = answer;
        }
        Ok(true)
    }
}

/// Effective confidence folding a step, its detail and all nested substeps.
pub(crate) fn step_effective_confidence(step: &Step) -> Confidence {
    let mut confidence = step.confidence;
    if let Some(detail) = &step.detail {
        confidence = confidence.combine(detail_confidence(detail));
    }
    for substep in &step.substeps {
        confidence = confidence.combine(step_effective_confidence(substep));
    }
    confidence
}

fn detail_confidence(detail: &StepDetail) -> Confidence {
    match detail {
        StepDetail::Calculations(lines) => lines.iter().fold(Confidence::Proved, |total, line| {
            total.combine(line.confidence)
        }),
        StepDetail::SubProof(proof) => proof.confidence,
        StepDetail::CaseSplit { items, .. } => {
            items.iter().fold(Confidence::Proved, |total, item| {
                total.combine(case_confidence(item))
            })
        }
        _ => Confidence::Proved,
    }
}

fn case_confidence(item: &crate::ast::CaseItem) -> Confidence {
    match item {
        crate::ast::CaseItem::Branch { subproof, .. } => subproof.confidence,
        crate::ast::CaseItem::Group { children, .. } => {
            children.iter().fold(Confidence::Proved, |total, child| {
                total.combine(case_confidence(child))
            })
        }
        crate::ast::CaseItem::ConditionalLeaf { .. } => Confidence::Proved,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::engine::plan;

    #[test]
    fn rule_obligation_tracks_quadratic_degree() {
        let registry = crate::rules::RuleRegistry::builtin().unwrap();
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

    #[test]
    fn budget_charge_saturates() {
        let mut budget = SolveBudget::new(3);
        budget.charge(2);
        assert_eq!(budget.remaining_subproof_steps, 1);
        budget.charge(5);
        assert_eq!(budget.remaining_subproof_steps, 0);
    }
}
