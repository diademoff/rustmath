//! Detail rendering: domain formatting, parametric branches, and alternative methods.

use std::collections::BTreeMap;

use math_core::display_ast::expr_to_display;
use math_core::rules::RuleRegistry;
use math_core::{
    AlternativeReport, AlternativeSolution, Answer, BaseSet, BranchReport, ConditionalBranch,
    Confidence, Constraint, Domain, Expr, RelOp, StepReport,
};

use crate::card::{AlternativeCard, ConditionalBranchCard, Locale, TextSpan};
use crate::catalog::Catalog;
use crate::render::render_step_cards;
pub(crate) use crate::render_sections::render_structured_sections;
use crate::render_spans::{
    condition_spans, localized, render_answer_spans, render_answer_text, render_confidence,
};
use crate::render_step_detail::substep_count;
use crate::{StepsError, TheoryCard};

/// Renders the active domain in the requested locale as plain text.
pub(crate) fn render_domain(domain: &Domain, locale: Locale) -> String {
    let base = domain_base_label(domain.base_set, locale);
    let constraints: Vec<_> = domain.constraints.iter().map(render_constraint).collect();
    if constraints.is_empty() {
        return base;
    }
    format!("{base}; {}", constraints.join("; "))
}

/// Renders the active domain as localized prose plus 2D TeX constraint spans.
pub(crate) fn render_domain_spans(domain: &Domain, locale: Locale) -> Vec<TextSpan> {
    let mut spans = vec![TextSpan::text(domain_base_label(domain.base_set, locale))];
    for constraint in &domain.constraints {
        if let Some(rel) = constraint_expr(constraint) {
            spans.push(TextSpan::text("; "));
            spans.push(TextSpan::math(expr_to_display(&rel)));
        }
    }
    spans
}

fn domain_base_label(base_set: BaseSet, locale: Locale) -> String {
    match base_set {
        BaseSet::Real => localized(locale, "real", "действительные числа"),
        BaseSet::Integer => localized(locale, "integer", "целые числа"),
        _ => localized(locale, "complex", "комплексные числа"),
    }
}

fn constraint_expr(constraint: &Constraint) -> Option<Expr> {
    let (op, expr) = match constraint {
        Constraint::NonZero(expr) => (RelOp::Neq, expr),
        Constraint::NonNegative(expr) => (RelOp::Ge, expr),
        Constraint::Positive(expr) => (RelOp::Gt, expr),
        Constraint::Negative(expr) => (RelOp::Lt, expr),
        Constraint::Zero(expr) => (RelOp::Eq, expr),
        _ => return None,
    };
    Some(Expr::rel(op, expr.clone(), Expr::int(0)))
}

fn render_constraint(constraint: &Constraint) -> String {
    match constraint {
        Constraint::NonZero(expr) => format!("{expr} != 0"),
        Constraint::NonNegative(expr) => format!("{expr} >= 0"),
        Constraint::Positive(expr) => format!("{expr} > 0"),
        Constraint::Negative(expr) => format!("{expr} < 0"),
        Constraint::Zero(expr) => format!("{expr} = 0"),
        _ => "constraint".to_owned(),
    }
}

/// Renders every parametric branch with its own step reports.
///
/// # Errors
///
/// Propagates catalog failures from branch step rendering.
pub(crate) fn render_branches(
    branches: &[ConditionalBranch],
    reports: &[BranchReport],
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<Vec<ConditionalBranchCard>, StepsError> {
    branches
        .iter()
        .enumerate()
        .map(|(index, branch)| {
            let step_reports: &[StepReport] = reports
                .iter()
                .find(|report| report.branch_index == index)
                .map_or(&[], |report| report.step_reports.as_slice());
            Ok(ConditionalBranchCard {
                condition_spans: condition_spans(&branch.condition, locale),
                steps: render_step_cards(
                    catalog,
                    registry,
                    locale,
                    &branch.steps,
                    step_reports,
                    Some(&branch.answer),
                    theory_cards,
                )?,
                answer_spans: render_answer_spans(
                    &branch.answer,
                    catalog,
                    locale,
                    branch.confidence,
                    false,
                ),
                domain: render_domain(&branch.domain, locale),
                domain_spans: render_domain_spans(&branch.domain, locale),
                confidence: branch.confidence,
                confidence_label: render_confidence(branch.confidence, locale),
            })
        })
        .collect()
}

pub(crate) fn method_label(
    method: &str,
    catalog: &Catalog,
    locale: Locale,
) -> Result<String, StepsError> {
    catalog.render(&format!("method_{method}"), &[], locale)
}

/// Renders one alternative method, including its branches and substeps.
///
/// # Errors
///
/// Propagates catalog failures from step, branch and answer rendering.
pub(crate) fn render_alternative(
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
    let branch_reports: &[BranchReport] =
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
        answer: render_answer_text(
            &alternative.answer,
            catalog,
            locale,
            alternative.confidence,
            false,
        ),
        answer_spans: render_answer_spans(
            &alternative.answer,
            catalog,
            locale,
            alternative.confidence,
            false,
        ),
        steps,
        domain: render_domain(&alternative.domain, locale),
        domain_spans: render_domain_spans(&alternative.domain, locale),
        verified,
        confidence: alternative.confidence,
        confidence_label: render_confidence(alternative.confidence, locale),
        verified_step_count,
        substep_count: substep_count(&alternative.steps),
        branches,
        structured_sections: render_structured_sections(&alternative.answer, locale),
    })
}
