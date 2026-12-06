//! Detail rendering: parametric branches and structured property sections.

use std::collections::BTreeMap;

use math_core::display_ast::{expr_to_display, interval_set_to_display};
use math_core::rules::RuleRegistry;
use math_core::{
    Answer, BaseSet, BranchReport, ComplexForm, ConditionalBranch, ConicProperties, Constraint,
    Domain, EigenResult, Expr, FunctionAnalysis, SeriesConvergence, StepReport,
};

use crate::card::{ConditionalBranchCard, Locale, PropertyRow, PropertySection, TextSpan};
use crate::catalog::Catalog;
use crate::render::render_step_cards;
use crate::render_m4_text::{
    conic_kind_text, extremum_text, parity_text, series_test_text, verdict_text,
};
use crate::render_spans::{condition_spans, localized, render_answer_spans, render_confidence};
use crate::{StepsError, TheoryCard};

/// Renders the active domain in the requested locale.
pub(crate) fn render_domain(domain: &Domain, locale: Locale) -> String {
    let base = match domain.base_set {
        BaseSet::Real => localized(locale, "real", "действительные числа"),
        BaseSet::Integer => localized(locale, "integer", "целые числа"),
        _ => localized(locale, "complex", "комплексные числа"),
    };
    let constraints: Vec<_> = domain.constraints.iter().map(render_constraint).collect();
    if constraints.is_empty() {
        return base;
    }
    format!("{base}; {}", constraints.join("; "))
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
                ),
                domain: render_domain(&branch.domain, locale),
                confidence: branch.confidence,
                confidence_label: render_confidence(branch.confidence, locale),
            })
        })
        .collect()
}

/// Renders structured property sections for answers that carry properties.
pub(crate) fn render_structured_sections(answer: &Answer, locale: Locale) -> Vec<PropertySection> {
    match answer {
        Answer::Conic(props) => conic_sections(props, locale),
        Answer::FunctionAnalysis(analysis) => function_sections(analysis, locale),
        Answer::Eigen(result) => eigen_sections(result, locale),
        Answer::Complex(form) => complex_sections(form, locale),
        Answer::Series(value) => series_sections(value, locale),
        _ => Vec::new(),
    }
}

fn section(
    id: &str,
    en: &str,
    ru: &str,
    locale: Locale,
    rows: Vec<PropertyRow>,
) -> PropertySection {
    PropertySection {
        id: id.to_owned(),
        title: localized(locale, en, ru),
        rows,
    }
}

fn row_spans(en: &str, ru: &str, value_spans: Vec<TextSpan>, locale: Locale) -> PropertyRow {
    PropertyRow {
        label: localized(locale, en, ru),
        value_spans,
    }
}

fn row_text(en: &str, ru: &str, text: String, locale: Locale) -> PropertyRow {
    row_spans(en, ru, vec![TextSpan::text(text)], locale)
}

fn row_expr(en: &str, ru: &str, expr: &Expr, locale: Locale) -> PropertyRow {
    row_spans(en, ru, vec![TextSpan::math(expr_to_display(expr))], locale)
}

fn math_list(items: &[Expr]) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            spans.push(TextSpan::text(", "));
        }
        spans.push(TextSpan::math(expr_to_display(item)));
    }
    spans
}

fn conic_sections(props: &ConicProperties, locale: Locale) -> Vec<PropertySection> {
    let rows = vec![
        row_text("Kind", "Вид", conic_kind_text(props.kind, locale), locale),
        row_expr("Canonical", "Каноническое", &props.canonical_eq, locale),
    ];
    vec![section(
        "conic",
        "Conic section",
        "Коническое сечение",
        locale,
        rows,
    )]
}

fn function_sections(analysis: &FunctionAnalysis, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![
        row_text(
            "Parity",
            "Чётность",
            parity_text(analysis.parity, locale),
            locale,
        ),
        row_text(
            "Domain",
            "Область",
            render_domain(&analysis.domain, locale),
            locale,
        ),
        row_spans("Zeros", "Нули", math_list(&analysis.x_intercepts), locale),
    ];
    if let Some(y_intercept) = &analysis.y_intercept {
        rows.push(row_expr("y-intercept", "Нулевое", y_intercept, locale));
    }
    if !analysis.critical_points.is_empty() {
        let points = math_list(&analysis.critical_points);
        rows.push(row_spans("Critical", "Критические", points, locale));
    }
    for extremum in &analysis.extrema {
        let text = extremum_text(extremum, locale);
        rows.push(row_text("Extremum", "Экстремум", text, locale));
    }
    vec![section(
        "function",
        "Function analysis",
        "Анализ функции",
        locale,
        rows,
    )]
}

fn eigen_sections(result: &EigenResult, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![row_expr(
        "Characteristic",
        "Характеристический",
        &result.char_poly,
        locale,
    )];
    for pair in &result.pairs {
        let label = localized(
            locale,
            &format!("Eigenvalue {}", pair.eigenvalue),
            &format!("Собственное значение {}", pair.eigenvalue),
        );
        let value_spans = pair
            .eigenvectors
            .first()
            .map_or_else(Vec::new, |vector| math_list(vector));
        rows.push(PropertyRow { label, value_spans });
    }
    vec![section(
        "eigen",
        "Eigenpairs",
        "Собственные пары",
        locale,
        rows,
    )]
}

fn complex_sections(form: &ComplexForm, locale: Locale) -> Vec<PropertySection> {
    let rows = vec![
        row_expr("Rectangular", "Алгебраическая", &form.rectangular, locale),
        row_expr("Modulus", "Модуль", &form.modulus, locale),
        row_expr("Argument", "Аргумент", &form.argument, locale),
        row_expr("Polar", "Полярная", &form.polar, locale),
        row_expr("Exponential", "Показательная", &form.exponential, locale),
    ];
    vec![section(
        "complex",
        "Complex form",
        "Комплексная форма",
        locale,
        rows,
    )]
}

fn series_sections(value: &SeriesConvergence, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![
        row_text(
            "Verdict",
            "Результат",
            verdict_text(value.verdict, locale),
            locale,
        ),
        row_text(
            "Test",
            "Признак",
            series_test_text(value.test, locale),
            locale,
        ),
    ];
    if let Some(radius) = &value.radius {
        rows.push(row_expr("Radius", "Радиус", radius, locale));
    }
    if let Some(interval) = &value.interval {
        let display = interval_set_to_display(std::slice::from_ref(interval));
        rows.push(row_spans(
            "Interval",
            "Интервал",
            vec![TextSpan::math(display)],
            locale,
        ));
    }
    if let Some(sum) = &value.sum {
        rows.push(row_expr("Sum", "Сумма", sum, locale));
    }
    vec![section("series", "Series", "Ряд", locale, rows)]
}
