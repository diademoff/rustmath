//! Projection of verified solver output into localized didactic cards.

use std::collections::BTreeMap;

use math_core::display_ast::{DisplayNode, annotate_step_diff};
use math_core::rules::RuleRegistry;
use math_core::{Answer, Expr, Report, Solution, Step, StepKind, StepReport};

use crate::StepsError;
use crate::TheoryCard;
use crate::card::{DidacticSolution, Locale, StepCard, TextSpan};
use crate::catalog::{Catalog, ordered_args};
use crate::render_arithmetic::calculations;
use crate::render_detail::{
    method_label, render_alternative, render_branches, render_domain, render_domain_spans,
    render_structured_sections,
};
use crate::render_parameters::display_answer;
use crate::render_spans::{
    render_answer_spans, render_answer_text, render_confidence, render_step_summary_spans,
    render_template_spans,
};
use crate::render_step_detail::{display_step, render_detail, substep_count};

/// Presentation options for rendered didactic output.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RenderOpts {
    /// Render improper rational answers as mixed numbers.
    pub mixed_answers: bool,
}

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
    render_solution_with_opts(solution, locale, RenderOpts::default())
}

/// Renders a verified solution using explicit presentation options.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog or rule registry fails to
/// load, or when a step has no explanation entry.
pub fn render_solution_with_opts(
    solution: &Solution,
    locale: Locale,
    opts: RenderOpts,
) -> Result<DidacticSolution, StepsError> {
    render_solution_with_report_opts(solution, &math_core::verify(solution), locale, opts)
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
    render_solution_with_report_opts(solution, report, locale, RenderOpts::default())
}

/// Renders a solution against a report using explicit presentation options.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog or rule registry fails to
/// load, or when a step has no explanation entry.
pub fn render_solution_with_report_opts(
    solution: &Solution,
    report: &Report,
    locale: Locale,
    opts: RenderOpts,
) -> Result<DidacticSolution, StepsError> {
    let catalog = Catalog::embedded_ref()?;
    let registry = registry()?;
    let mut theory_cards = BTreeMap::new();
    let shown = display_answer(&solution.steps, &solution.target_vars, &solution.answer);
    let steps = render_step_cards(
        catalog,
        registry,
        locale,
        &solution.steps,
        &report.step_reports,
        Some(&shown),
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
    let (answer, answer_spans) = answer_pair(&shown, catalog, locale, solution.confidence, opts);
    Ok(DidacticSolution {
        problem: solution.problem.to_string(),
        method_id: solution.method,
        method_label: method_label(solution.method.as_str(), &solution.steps, catalog, locale)?,
        answer,
        answer_spans,
        steps,
        alternatives,
        domain: render_domain(&solution.domain, locale),
        domain_spans: render_domain_spans(&solution.domain, locale),
        verified: report.passed(),
        confidence: solution.confidence,
        confidence_label: render_confidence(solution.confidence, locale),
        alternative_eligible_count: solution.alternative_eligible_count,
        verified_step_count: skeleton_steps(solution),
        substep_count: substep_count(&solution.steps),
        branches,
        structured_sections: render_structured_sections(&solution.answer, locale),
        theory_cards,
    })
}
/// Renders the answer-only preview using explicit presentation options.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog fails to load.
pub fn render_preview_with_opts(
    solution: &Solution,
    locale: Locale,
    opts: RenderOpts,
) -> Result<DidacticSolution, StepsError> {
    render_preview_with_report_opts(solution, &math_core::verify(solution), locale, opts)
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
    render_preview_with_report_opts(solution, report, locale, RenderOpts::default())
}

/// Renders the answer-only preview using explicit presentation options.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog fails to load.
pub fn render_preview_with_report_opts(
    solution: &Solution,
    report: &Report,
    locale: Locale,
    opts: RenderOpts,
) -> Result<DidacticSolution, StepsError> {
    let catalog = Catalog::embedded_ref()?;
    let shown = display_answer(&solution.steps, &solution.target_vars, &solution.answer);
    let (answer, answer_spans) = answer_pair(&shown, catalog, locale, solution.confidence, opts);
    Ok(DidacticSolution {
        problem: solution.problem.to_string(),
        method_id: solution.method,
        method_label: method_label(solution.method.as_str(), &solution.steps, catalog, locale)?,
        steps: Vec::new(),
        answer,
        answer_spans,
        alternatives: Vec::new(),
        domain: render_domain(&solution.domain, locale),
        domain_spans: render_domain_spans(&solution.domain, locale),
        verified: report.passed(),
        confidence: solution.confidence,
        confidence_label: render_confidence(solution.confidence, locale),
        alternative_eligible_count: solution.alternative_eligible_count,
        verified_step_count: skeleton_steps(solution),
        substep_count: substep_count(&solution.steps),
        branches: Vec::new(),
        structured_sections: Vec::new(),
        theory_cards: BTreeMap::new(),
    })
}

fn registry() -> Result<&'static RuleRegistry, StepsError> {
    RuleRegistry::builtin_ref().map_err(|error| StepsError::Registry(error.to_string()))
}

fn answer_pair(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: math_core::Confidence,
    opts: RenderOpts,
) -> (String, Vec<TextSpan>) {
    (
        render_answer_text(answer, catalog, locale, confidence, opts.mixed_answers),
        render_answer_spans(answer, catalog, locale, confidence, opts.mixed_answers),
    )
}

fn display_sides(step: &Step) -> (DisplayNode, DisplayNode) {
    let before_owned = if step.rule.as_str() == "vector_norm_expand"
        && matches!(step.before, math_core::Expr::Matrix(_))
    {
        Some(math_core::Expr::func(
            math_core::FuncKind::Abs,
            vec![step.before.clone()],
        ))
    } else {
        None
    };
    let mut before = display_step(before_owned.as_ref().unwrap_or(&step.before), step);
    let mut after = display_step(&step.after, step);
    if step.kind == StepKind::Transform {
        annotate_step_diff(&mut before, &mut after, &step.obligation);
    }
    (before, after)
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
    render_step_cards_with(
        catalog,
        registry,
        locale,
        steps,
        reports,
        final_answer,
        false,
        theory_cards,
    )
}

/// Renders steps, treating missing reports as passed when `fallback_ok` is set.
///
/// # Errors
///
/// Propagates catalog failures from step and theory rendering.
#[allow(clippy::too_many_arguments)]
pub(crate) fn render_step_cards_with(
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    steps: &[Step],
    reports: &[StepReport],
    final_answer: Option<&Answer>,
    fallback_ok: bool,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<Vec<StepCard>, StepsError> {
    let context = Context {
        catalog,
        registry,
        locale,
        fallback_ok,
        steps,
    };
    render_with_context(&context, steps, reports, final_answer, theory_cards)
}

fn render_with_context(
    context: &Context<'_>,
    steps: &[Step],
    reports: &[StepReport],
    final_answer: Option<&Answer>,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<Vec<StepCard>, StepsError> {
    let mut cards = steps
        .iter()
        .enumerate()
        .map(|(index, step)| {
            let answer = final_answer.filter(|_| index + 1 == steps.len());
            context.step(index, step, reports, answer, theory_cards)
        })
        .collect::<Result<Vec<_>, _>>()?;
    crate::render_focus::refine(&mut cards, steps, context.locale);
    crate::render_matrix::refine(&mut cards, steps, final_answer);
    Ok(cards)
}

#[derive(Clone, Copy)]
struct Context<'a> {
    steps: &'a [Step],
    catalog: &'a Catalog,
    registry: &'a RuleRegistry,
    locale: Locale,
    fallback_ok: bool,
}
impl Context<'_> {
    fn caption(
        &self,
        title: &str,
        theory: &str,
        explain_key: &str,
        args: &[Expr],
    ) -> Result<(String, Vec<TextSpan>, Option<TheoryCard>), StepsError> {
        let why = self.catalog.theory_card_for(theory, explain_key).cloned();
        let text = self.catalog.render(title, args, self.locale)?;
        let title_spans = render_template_spans(self.catalog, title, args, self.locale)?;
        Ok((text, title_spans, why))
    }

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
        let key = rule.map_or(rule_id, |r| r.spec().explain_key.as_str());
        let args = rule.map_or_else(|| step.args.clone(), |rule| ordered_args(rule, step));
        let report = reports.iter().find(|report| report.step_index == index);
        let passed = report.map_or(self.fallback_ok, StepReport::passed);
        let extra = calculations(self.steps, step, final_answer, self.locale, report);
        let geometric = rule_id == "series_convergence_test" && extra.is_some();
        let (title, theory) = crate::render_caption::keys(self.steps, index, key, geometric);
        let (text, title_spans, why) = self.caption(title, theory, key, &args)?;
        if let Some(card) = &why {
            theory_cards
                .entry(card.rule_id.clone())
                .or_insert_with(|| card.clone());
        }
        let detail = step
            .detail
            .as_ref()
            .map(|detail| {
                render_detail(
                    detail,
                    self.catalog,
                    self.registry,
                    self.locale,
                    passed,
                    theory_cards,
                )
            })
            .transpose()?
            .or(extra);
        let substeps = self.substeps(step, report, passed, theory_cards)?;
        let (before_display, after_display) = display_sides(step);
        Ok(StepCard {
            index,
            rule_id: rule_id.to_owned(),
            explain_key: title.to_owned(),
            text,
            before: step.before.to_string(),
            after: step.after.to_string(),
            verified: passed,
            confidence: step.confidence,
            confidence_label: render_confidence(step.confidence, self.locale),
            why_id: why.as_ref().map(|card| card.rule_id.clone()),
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
            before_display: Some(before_display),
            after_display: Some(after_display),
            detail,
            substeps,
        })
    }
    fn substeps(
        &self,
        step: &Step,
        report: Option<&StepReport>,
        passed: bool,
        theory_cards: &mut BTreeMap<String, TheoryCard>,
    ) -> Result<Vec<StepCard>, StepsError> {
        if step.substeps.is_empty() {
            return Ok(Vec::new());
        }
        let reports = report.map_or(&[][..], |report| report.substep_reports.as_slice());
        let context = Context {
            fallback_ok: passed,
            steps: &step.substeps,
            ..*self
        };
        render_with_context(&context, &step.substeps, reports, None, theory_cards)
    }
}

#[cfg(test)]
mod tests {
    use crate::{Locale, catalog::Catalog};

    #[test]
    fn every_method_id_has_en_and_ru_catalog_labels() {
        let catalog = Catalog::embedded_ref();
        assert!(catalog.is_ok(), "embedded catalog must load");
        let Ok(catalog) = catalog else { return };
        for &method in math_core::MethodId::ALL {
            for locale in [Locale::En, Locale::Ru] {
                let key = format!("method_{}", method.as_str());
                assert!(
                    catalog
                        .render(&key, &[], locale)
                        .is_ok_and(|text| !text.is_empty()),
                    "missing or empty catalog label for {key} ({locale:?})"
                );
            }
        }
    }
}
