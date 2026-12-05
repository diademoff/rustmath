//! Per-method plan execution with rule/kernel backtracking.

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Confidence, Constraint, Domain, Expr, MethodId, Opts, PhaseId, RuleId, Step,
    Unsupported, VerifyFailure,
};
use crate::canon::canon;
use crate::rules::{CompiledRule, Pattern, RuleRegistry, eval_require, match_pattern};
use crate::verify::{VerificationContext, verify_step};

use super::classifier::Classification;
use super::{kernels, plan};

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
    let current = canon(&classification.problem).map_err(RunError::Unsupported)?;
    let mut state = State {
        classification,
        method,
        limit: opts.max_steps(),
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
            let step = Step {
                rule: RuleId::new(rule.id()),
                before: self.current.clone(),
                after,
                obligation: plan::rule_obligation(rule, &self.classification.kind, &env),
                confidence: Confidence::Proved,
                args: env.values().cloned().collect(),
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
        )
        .map_err(RunError::Unsupported)?;
        let Some(outcome) = outcome else {
            return Ok(false);
        };
        let step = Step {
            rule: RuleId::new(kernel_rule(phase)),
            before: self.current.clone(),
            after: outcome.step.after,
            obligation: outcome.step.obligation,
            confidence: Confidence::Proved,
            args: outcome.step.args,
        };
        self.try_commit(step, outcome.answer, terminal, &outcome.guards)
    }

    fn try_commit(
        &mut self,
        step: Step,
        answer: Option<Answer>,
        terminal: bool,
        guards: &[Constraint],
    ) -> Result<bool, RunError> {
        let mut next_domain = self.domain.clone();
        for guard in guards {
            next_domain.insert(guard.clone());
        }
        let key = (step.after.clone(), next_domain.clone());
        if !terminal && key == (self.current.clone(), self.domain.clone()) {
            return Ok(false);
        }
        if !terminal && self.visited.contains(&key) {
            return Ok(false);
        }
        if self.steps.len() >= self.limit {
            return Err(RunError::StepLimit {
                method: self.method,
                limit: self.limit,
            });
        }
        let report = {
            let context = VerificationContext {
                original_problem: &self.classification.problem,
                target_var: self.classification.target.as_ref(),
                target_vars: &self.classification.target_vars,
                active_domain: &next_domain,
                answer: answer.as_ref(),
            };
            verify_step(&context, &step, self.steps.len())
        };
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

fn guard_constraint(
    text: &str,
    env: &std::collections::BTreeMap<String, Expr>,
) -> Option<Constraint> {
    for (operator, build) in [
        ("!=", Constraint::non_zero as fn(Expr) -> Constraint),
        (">=", Constraint::non_negative),
        (">", Constraint::positive),
    ] {
        if let Some((left, right)) = text.split_once(operator) {
            let expr = if right.trim() == "0" {
                instantiate_text(left, env)?
            } else if left.trim() == "0" {
                instantiate_text(right, env)?
            } else {
                return None;
            };
            return Some(build(expr));
        }
    }
    None
}

fn instantiate_text(text: &str, env: &std::collections::BTreeMap<String, Expr>) -> Option<Expr> {
    Pattern::parse(text.trim()).ok()?.instantiate(env).ok()
}

#[rustfmt::skip]
fn kernel_rule(phase: PhaseId) -> &'static str {
    match phase {
        PhaseId::NormalizeExpr => "kernel_normalize_expr",
        PhaseId::EvalExactArith => "kernel_eval_exact_arith",
        PhaseId::ReduceFractions => "kernel_reduce_fractions",
        PhaseId::FinalCanonical => "kernel_final_canonical",
        PhaseId::NormalizeSides => "kernel_normalize_sides",
        PhaseId::NormalizeStandardForm => "kernel_normalize_standard_form",
        PhaseId::FactorQuadratic => "kernel_factor_quadratic",
        PhaseId::DivideLeadingCoeff => "kernel_divide_leading_coeff",
        PhaseId::MoveVarsLeft => "kernel_move_vars_left",
        PhaseId::MoveConstsRight => "kernel_move_consts_right",
        PhaseId::CombineLikeTerms => "kernel_combine_like_terms",
        PhaseId::IdentifyCoeffs => "kernel_identify_coeffs",
        PhaseId::ComputeDiscriminant => "kernel_compute_discriminant",
        PhaseId::ApplyQuadraticFormula => "kernel_apply_quadratic_formula",
        PhaseId::SimplifyRadicals => "kernel_simplify_radicals",
        PhaseId::ZeroProductSplit => "kernel_zero_product_split",
        PhaseId::SolveLinearFactors => "kernel_solve_linear_factors",
        PhaseId::ClearDenominators => "kernel_clear_denominators",
        PhaseId::IsolateRadical => "kernel_isolate_radical",
        PhaseId::RaiseBothSides => "kernel_raise_both_sides",
        PhaseId::ApplyInjective => "kernel_apply_injective",
        PhaseId::BuildSignChart => "kernel_build_sign_chart",
        PhaseId::FilterDomainRoots => "kernel_filter_domain_roots",
        PhaseId::AnalyzeParameters => "kernel_analyze_parameters",
        PhaseId::VerifyAnswer => "kernel_verify_answer", _ => "kernel_unsupported",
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
        assert!(visited.contains(&state));
        assert!(!visited.contains(&(Expr::int(2), Domain::real())));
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
