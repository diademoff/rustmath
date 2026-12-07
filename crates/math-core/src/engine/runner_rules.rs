//! Rule-phase dispatch and ordered explanation arguments.

use crate::ast::{Confidence, MethodId, PhaseId, RuleId, Step, StepKind};
use crate::canon::canon;
use crate::rules::{CompiledRule, Pattern, eval_require, match_pattern};

use super::kernels;
use super::plan;
use super::runner::{RunError, State};
use super::runner_helpers::{guard_constraint, kernel_rule};

impl State<'_> {
    pub(crate) fn run_rule_phase(
        &mut self,
        registry: &crate::rules::RuleRegistry,
        phase: crate::ast::PhaseId,
        terminal: bool,
    ) -> Result<bool, RunError> {
        let rules = registry.for_phase_method(phase, self.method);
        for rule in rules {
            if let Some(kernel_name) = rule.spec().kernel.as_deref() {
                let Some(outcome) = kernels::apply_named(
                    kernel_name,
                    rule.id(),
                    self.method,
                    &self.current,
                    &self.classification.problem,
                    self.classification.target.as_ref(),
                    &self.classification.target_vars,
                    self.allow_complex,
                )
                .map_err(RunError::Unsupported)?
                else {
                    continue;
                };
                let terminal = terminal || outcome.answer.is_some();
                if self.commit_outcome(RuleId::new(rule.id()), outcome, terminal)? {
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
            let args = if rule.spec().explain_args.is_empty() {
                env.values().cloned().collect()
            } else {
                rule.spec()
                    .explain_args
                    .iter()
                    .filter_map(|name| env.get(name).cloned())
                    .collect()
            };
            let step = Step {
                rule: RuleId::new(rule.id()),
                before: self.current.clone(),
                after,
                kind: Step::default_kind_for(&obligation),
                obligation,
                confidence: Confidence::Proved,
                args,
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
}

impl State<'_> {
    pub(crate) fn run_kernel_phase(
        &mut self,
        phase: PhaseId,
        terminal: bool,
    ) -> Result<bool, RunError> {
        if self.method == MethodId::ArithmeticStandard
            && phase == PhaseId::FinalCanonical
            && (self.answer.is_some() || !self.steps.is_empty())
        {
            return Ok(false);
        }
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
        let Some(mut outcome) = outcome else {
            return Ok(false);
        };
        if self.method == MethodId::ArithmeticStandard
            && phase == PhaseId::FinalCanonical
            && self.steps.is_empty()
            && outcome.step.after == self.current
            && outcome.answer.is_some()
        {
            outcome.step.kind = StepKind::Conclusion;
        }
        self.commit_outcome(RuleId::new(kernel_rule(phase)), outcome, terminal)
    }
}
