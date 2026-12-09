//! Mapping from didactic cards and verifier reports into frozen DTO v2.

use std::collections::BTreeMap;

use math_core::{
    AlternativeSolution, Confidence, Report, Solution, StepKind, parse_protocol, to_expr,
};
use math_steps::{
    AlternativeCard, ConditionalBranchCard, DidacticSolution, PropertySection, StepCard, TheoryCard,
};

use crate::api_map_detail::map_detail;
use crate::dto::{
    AlternativeDto, LocaleDto, SolveRequest, SolveResponse, StepCardDto, TheoryCardDto,
    VerifySummaryDto,
};
use crate::dto_detail::{ActionHintDto, ConditionalBranchDto, PropertyRowDto, PropertySectionDto};

/// Projects a fully rendered solution into the wire response.
pub(crate) fn map_didactic(
    solution: &Solution,
    report: &Report,
    didactic: DidacticSolution,
    request: &SolveRequest,
    available_actions: Vec<ActionHintDto>,
) -> SolveResponse {
    let theory_cards = map_theory_cards(&didactic.theory_cards, request.locale);
    let steps = map_steps(&didactic.steps, request.locale, &theory_cards);
    let alternatives = map_alternatives(
        &solution.alternatives,
        &didactic.alternatives,
        request.locale,
        &theory_cards,
    );
    let branches = map_branches(&didactic.branches, request.locale, &theory_cards);
    let alternative_forms = crate::alt_forms::alternative_forms(&solution.answer, &didactic.answer);
    let alternative_form_spans =
        crate::alt_forms_spans::alternative_form_spans(&solution.answer, &didactic.answer);
    let plot = if request.preview_only {
        None
    } else {
        crate::plot_builder::build_plot(solution, request.locale)
    };
    SolveResponse {
        ok: true,
        problem: didactic.problem,
        method_id: solution.method.as_str().to_owned(),
        method_label: didactic.method_label,
        answer: didactic.answer,
        alternative_forms,
        alternative_form_spans,
        domain: didactic.domain,
        domain_spans: didactic.domain_spans,
        steps,
        alternatives,
        verify: VerifySummaryDto {
            passed: report.passed(),
            step_count: to_u32(primary_and_branch_steps(report)),
            overall_confidence: confidence_label(report.overall_confidence()),
            confidence_label: didactic.confidence_label.clone(),
        },
        error: None,
        answer_spans: didactic.answer_spans,
        verified: didactic.verified,
        confidence: confidence_label(Some(didactic.confidence)),
        confidence_label: didactic.confidence_label,
        verified_step_count: to_u32(didactic.verified_step_count),
        substep_count: to_u32(didactic.substep_count),
        branches,
        structured_sections: map_sections(&didactic.structured_sections),
        is_preview: request.preview_only,
        alternative_eligible_count: didactic.alternative_eligible_count,
        available_actions,
        theory_cards,
        editor_protocol: request.protocol_input.clone(),
        plot,
    }
}

fn primary_and_branch_steps(report: &Report) -> usize {
    report.step_reports.len()
        + report
            .branch_reports
            .iter()
            .map(|branch| branch.step_reports.len())
            .sum::<usize>()
}

fn map_theory_cards(
    cards: &BTreeMap<String, TheoryCard>,
    locale: LocaleDto,
) -> BTreeMap<String, TheoryCardDto> {
    cards
        .iter()
        .map(|(rule_id, card)| (rule_id.clone(), map_theory_card(card, locale)))
        .collect()
}

fn map_theory_card(card: &TheoryCard, locale: LocaleDto) -> TheoryCardDto {
    let (explanation, explanation_spans, formula_spans, example_after_spans) = match locale {
        LocaleDto::En => (
            &card.text_en,
            &card.text_spans_en,
            &card.formula_spans_en,
            &card.example_after_spans_en,
        ),
        LocaleDto::Ru => (
            &card.text_ru,
            &card.text_spans_ru,
            &card.formula_spans_ru,
            &card.example_after_spans_ru,
        ),
    };
    TheoryCardDto {
        rule_id: card.rule_id.clone(),
        formula: card.formula.clone(),
        explanation: explanation.clone(),
        explanation_spans: explanation_spans.clone(),
        example_before: render_example(&card.example_before),
        example_after: render_example(&card.example_after),
        formula_spans: formula_spans.clone(),
        example_before_display: card.example_before_display.clone(),
        example_after_display: card.example_after_display.clone(),
        example_after_spans: example_after_spans.clone(),
    }
}

fn render_example(raw: &str) -> String {
    let Ok(node) = parse_protocol(raw) else {
        return raw.to_owned();
    };
    to_expr(&node).map_or_else(|_| raw.to_owned(), |expr| expr.to_string())
}

pub(crate) fn map_steps(
    cards: &[StepCard],
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> Vec<StepCardDto> {
    cards
        .iter()
        .map(|card| map_step(card, locale, theory_cards))
        .collect()
}

fn map_step(
    card: &StepCard,
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> StepCardDto {
    let deduplicated = card
        .why_id
        .as_deref()
        .is_some_and(|rule_id| theory_cards.contains_key(rule_id));
    let why = if deduplicated {
        None
    } else {
        card.why.as_ref().map(|why| map_theory_card(why, locale))
    };
    StepCardDto {
        index: to_u32(card.index),
        rule_id: card.rule_id.clone(),
        explain_key: card.explain_key.clone(),
        text: card.text.clone(),
        before: card.before.clone(),
        after: card.after.clone(),
        verified: card.verified,
        confidence: confidence_label(Some(card.confidence)),
        confidence_label: card.confidence_label.clone(),
        why,
        kind: match card.kind {
            StepKind::Conclusion => "conclusion".to_owned(),
            _ => "transform".to_owned(),
        },
        title_spans: card.title_spans.clone(),
        summary_spans: card.summary_spans.clone(),
        before_display: card.before_display.clone(),
        after_display: card.after_display.clone(),
        editor_protocol: None,
        detail: card
            .detail
            .as_ref()
            .map(|detail| map_detail(detail, locale, theory_cards)),
        substeps: map_steps(&card.substeps, locale, theory_cards),
        why_id: card.why_id.clone(),
    }
}

fn map_alternatives(
    solutions: &[AlternativeSolution],
    cards: &[AlternativeCard],
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> Vec<AlternativeDto> {
    cards
        .iter()
        .enumerate()
        .map(|(index, card)| {
            let alternative_forms = solutions
                .get(index)
                .map(|solution| crate::alt_forms::alternative_forms(&solution.answer, &card.answer))
                .unwrap_or_default();
            let alternative_form_spans = solutions
                .get(index)
                .map(|solution| {
                    crate::alt_forms_spans::alternative_form_spans(&solution.answer, &card.answer)
                })
                .unwrap_or_default();
            AlternativeDto {
                method_id: card.method_id.as_str().to_owned(),
                method_label: card.method_label.clone(),
                steps: map_steps(&card.steps, locale, theory_cards),
                answer: card.answer.clone(),
                alternative_forms,
                alternative_form_spans,
                answer_spans: card.answer_spans.clone(),
                domain: card.domain.clone(),
                domain_spans: card.domain_spans.clone(),
                verified: card.verified,
                confidence: confidence_label(Some(card.confidence)),
                confidence_label: card.confidence_label.clone(),
                verified_step_count: to_u32(card.verified_step_count),
                substep_count: to_u32(card.substep_count),
                branches: map_branches(&card.branches, locale, theory_cards),
                structured_sections: map_sections(&card.structured_sections),
            }
        })
        .collect()
}

fn map_branches(
    cards: &[ConditionalBranchCard],
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> Vec<ConditionalBranchDto> {
    cards
        .iter()
        .map(|card| ConditionalBranchDto {
            condition_spans: card.condition_spans.clone(),
            steps: map_steps(&card.steps, locale, theory_cards),
            answer_spans: card.answer_spans.clone(),
            domain: card.domain.clone(),
            domain_spans: card.domain_spans.clone(),
            confidence: confidence_label(Some(card.confidence)),
            confidence_label: card.confidence_label.clone(),
        })
        .collect()
}

fn map_sections(sections: &[PropertySection]) -> Vec<PropertySectionDto> {
    sections
        .iter()
        .map(|section| PropertySectionDto {
            id: section.id.clone(),
            title: section.title.clone(),
            rows: section
                .rows
                .iter()
                .map(|row| PropertyRowDto {
                    label: row.label.clone(),
                    value_spans: row.value_spans.clone(),
                })
                .collect(),
        })
        .collect()
}

pub(crate) fn confidence_label(confidence: Option<Confidence>) -> String {
    match confidence {
        Some(Confidence::Proved) => "proved".to_owned(),
        Some(Confidence::Numeric) => "numeric".to_owned(),
        Some(_) | None => "none".to_owned(),
    }
}
pub(crate) fn to_u32(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}
