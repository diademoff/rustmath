//! Projection of verified solver output into localized didactic cards.

use std::collections::BTreeMap;

use math_core::display_ast::expr_to_display;
use math_core::rules::RuleRegistry;
use math_core::{
    AlternativeReport, AlternativeSolution, Answer, Confidence, Report, Solution, Step, StepReport,
};

use crate::StepsError;
use crate::TheoryCard;
use crate::card::{AlternativeCard, DidacticSolution, Locale, StepCard};
use crate::catalog::{Catalog, ordered_args};
use crate::render_detail::{render_branches, render_domain, render_structured_sections};
use crate::render_spans::{
    render_answer_spans, render_answer_text, render_confidence, render_step_summary_spans,
    render_template_spans,
};

/// Renders a verified solution into localized step cards.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog or rule registry fails to
/// load, or when a step has no explanation entry.
pub fn render_solution(
    solution: &Solution,
    locale: Locale,
) -> Result<DidacticSolution, StepsError> {
    render_solution_with_report(solution, &math_core::verify(solution), locale)
}

/// Renders a solution against an existing verification report.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog or rule registry fails to
/// load, or when a step has no explanation entry.
pub fn render_solution_with_report(
    solution: &Solution,
    report: &Report,
    locale: Locale,
) -> Result<DidacticSolution, StepsError> {
    let catalog = Catalog::embedded_ref()?;
    let registry = registry()?;
    let mut theory_cards = BTreeMap::new();
    let steps = render_step_cards(
        catalog,
        registry,
        locale,
        &solution.steps,
        &report.step_reports,
        Some(&solution.answer),
        &mut theory_cards,
    )?;
    let alternatives = solution
        .alternatives
        .iter()
        .enumerate()
        .map(|(index, alternative)| {
            render_alternative(
                catalog,
                registry,
                locale,
                alternative,
                report.alternative_reports.get(index),
                &mut theory_cards,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let branches = match &solution.answer {
        Answer::Conditional { branches } => render_branches(
            branches,
            &report.branch_reports,
            catalog,
            registry,
            locale,
            &mut theory_cards,
        )?,
        _ => Vec::new(),
    };
    Ok(DidacticSolution {
        problem: solution.problem.to_string(),
        method_id: solution.method,
        method_label: method_label(solution.method.as_str(), catalog, locale)?,
        answer: render_answer_text(&solution.answer, catalog, locale, solution.confidence),
        answer_spans: render_answer_spans(&solution.answer, catalog, locale, solution.confidence),
        steps,
        alternatives,
        domain: render_domain(&solution.domain, locale),
        verified: report.passed(),
        confidence: solution.confidence,
        confidence_label: render_confidence(solution.confidence, locale),
        alternative_eligible_count: solution.alternative_eligible_count,
        verified_step_count: skeleton_steps(solution),
        substep_count: 0,
        branches,
        structured_sections: render_structured_sections(&solution.answer, locale),
        theory_cards,
    })
}

/// Renders the answer-only preview of a solution against a report.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog fails to load.
pub fn render_preview_with_report(
    solution: &Solution,
    report: &Report,
    locale: Locale,
) -> Result<DidacticSolution, StepsError> {
    let catalog = Catalog::embedded_ref()?;
    Ok(DidacticSolution {
        problem: solution.problem.to_string(),
        method_id: solution.method,
        method_label: method_label(solution.method.as_str(), catalog, locale)?,
        steps: Vec::new(),
        answer: render_answer_text(&solution.answer, catalog, locale, solution.confidence),
        answer_spans: render_answer_spans(&solution.answer, catalog, locale, solution.confidence),
        alternatives: Vec::new(),
        domain: render_domain(&solution.domain, locale),
        verified: report.passed(),
        confidence: solution.confidence,
        confidence_label: render_confidence(solution.confidence, locale),
        alternative_eligible_count: solution.alternative_eligible_count,
        verified_step_count: skeleton_steps(solution),
        substep_count: 0,
        branches: Vec::new(),
        structured_sections: Vec::new(),
        theory_cards: BTreeMap::new(),
    })
}

fn registry() -> Result<&'static RuleRegistry, StepsError> {
    RuleRegistry::builtin_ref().map_err(|error| StepsError::Registry(error.to_string()))
}

fn method_label(method: &str, catalog: &Catalog, locale: Locale) -> Result<String, StepsError> {
    catalog.render(&format!("method_{method}"), &[], locale)
}

fn skeleton_steps(solution: &Solution) -> usize {
    let branch_steps = match &solution.answer {
        Answer::Conditional { branches } => branches.iter().map(|branch| branch.steps.len()).sum(),
        _ => 0,
    };
    solution.steps.len() + branch_steps
}

/// Renders ordered step cards, deduplicating theory cards into the shared map.
///
/// # Errors
///
/// Propagates catalog failures from step and theory rendering.
pub(crate) fn render_step_cards(
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    steps: &[Step],
    reports: &[StepReport],
    final_answer: Option<&Answer>,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<Vec<StepCard>, StepsError> {
    let context = Context {
        catalog,
        registry,
        locale,
    };
    steps
        .iter()
        .enumerate()
        .map(|(index, step)| {
            let answer = final_answer.filter(|_| index + 1 == steps.len());
            context.step(index, step, reports, answer, theory_cards)
        })
        .collect()
}

struct Context<'a> {
    catalog: &'a Catalog,
    registry: &'a RuleRegistry,
    locale: Locale,
}

impl Context<'_> {
    fn step(
        &self,
        index: usize,
        step: &Step,
        reports: &[StepReport],
        final_answer: Option<&Answer>,
        theory_cards: &mut BTreeMap<String, TheoryCard>,
    ) -> Result<StepCard, StepsError> {
        let rule_id = step.rule.as_str();
        let rule = self.registry.get(rule_id);
        let explain_key = rule.map_or_else(
            || rule_id.to_owned(),
            |rule| rule.spec().explain_key.clone(),
        );
        let args = rule.map_or_else(|| step.args.clone(), |rule| ordered_args(rule, step));
        let text = self.catalog.render(&explain_key, &args, self.locale)?;
        let title_spans = render_template_spans(self.catalog, &explain_key, &args, self.locale)?;
        let why = self.catalog.theory_card(rule_id).cloned();
        if let Some(card) = &why {
            theory_cards
                .entry(rule_id.to_owned())
                .or_insert_with(|| card.clone());
        }
        let report = reports.iter().find(|report| report.step_index == index);
        Ok(StepCard {
            index,
            rule_id: rule_id.to_owned(),
            explain_key,
            text,
            before: step.before.to_string(),
            after: step.after.to_string(),
            verified: report.is_some_and(|report| report.failure.is_none()),
            confidence: step.confidence,
            confidence_label: render_confidence(step.confidence, self.locale),
            why_id: why.as_ref().map(|_| rule_id.to_owned()),
            why,
            kind: step.kind,
            title_spans,
            summary_spans: render_step_summary_spans(
                step,
                final_answer,
                self.catalog,
                self.locale,
                step.confidence,
            ),
            before_display: Some(expr_to_display(&step.before)),
            after_display: Some(expr_to_display(&step.after)),
        })
    }
}

fn render_alternative(
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    alternative: &AlternativeSolution,
    report: Option<&AlternativeReport>,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<AlternativeCard, StepsError> {
    let reports: &[StepReport] = report.map_or(&[], |report| report.step_reports.as_slice());
    let steps = render_step_cards(
        catalog,
        registry,
        locale,
        &alternative.steps,
        reports,
        Some(&alternative.answer),
        theory_cards,
    )?;
    let branch_reports: &[math_core::BranchReport] =
        report.map_or(&[], |report| report.branch_reports.as_slice());
    let branches = match &alternative.answer {
        Answer::Conditional { branches } => render_branches(
            branches,
            branch_reports,
            catalog,
            registry,
            locale,
            theory_cards,
        )?,
        _ => Vec::new(),
    };
    let verified = match report {
        Some(report) => report.passed(),
        None => alternative.confidence == Confidence::Proved,
    };
    let verified_step_count = steps.len()
        + branches
            .iter()
            .map(|branch| branch.steps.len())
            .sum::<usize>();
    Ok(AlternativeCard {
        method_id: alternative.method,
        method_label: method_label(alternative.method.as_str(), catalog, locale)?,
        answer: render_answer_text(&alternative.answer, catalog, locale, alternative.confidence),
        answer_spans: render_answer_spans(
            &alternative.answer,
            catalog,
            locale,
            alternative.confidence,
        ),
        steps,
        domain: render_domain(&alternative.domain, locale),
        verified,
        confidence: alternative.confidence,
        confidence_label: render_confidence(alternative.confidence, locale),
        verified_step_count,
        substep_count: 0,
        branches,
        structured_sections: render_structured_sections(&alternative.answer, locale),
    })
}

#[cfg(test)]
mod tests {
    use math_core::MethodId;

    use crate::{Locale, catalog::Catalog};

    #[test]
    fn every_method_id_has_en_and_ru_catalog_labels() {
        let catalog = Catalog::embedded_ref();
        assert!(catalog.is_ok(), "embedded catalog must load");
        let Ok(catalog) = catalog else {
            return;
        };
        for &method in MethodId::ALL {
            let key = format!("method_{}", method.as_str());
            for locale in [Locale::En, Locale::Ru] {
                let rendered = catalog.render(&key, &[], locale);
                assert!(
                    rendered.as_ref().is_ok_and(|text| !text.is_empty()),
                    "missing or empty catalog label for {key} ({locale:?})"
                );
            }
        }
    }
}
