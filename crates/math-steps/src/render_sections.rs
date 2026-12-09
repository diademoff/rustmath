//! Structured TeX property sections for M4 answers.

#![forbid(unsafe_code)]

use math_core::display_ast::{AtomKind, DisplayNode, expr_to_display, interval_set_to_display};
use math_core::{
    Answer, ComplexForm, ConicProperties, EigenResult, Expr, FunctionAnalysis, RelOp,
    SeriesConvergence, SymbolId,
};

use crate::card::{Locale, PropertyRow, PropertySection, TextSpan};
use crate::render_detail::render_domain_spans;
use crate::render_m4_spans::{
    asymptote_spans, column_vector_display, extremum_spans, math_list_spans, point_spans,
    points_list_spans,
};
use crate::render_m4_text::{conic_kind_text, parity_text, series_test_text, verdict_text};
use crate::render_spans::localized;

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

fn conic_sections(props: &ConicProperties, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![
        row_text("Kind", "Вид", conic_kind_text(props.kind, locale), locale),
        row_expr("Canonical", "Каноническое", &props.canonical_eq, locale),
    ];
    if let Some((x, y)) = &props.center {
        rows.push(row_spans("Center", "Центр", point_spans(x, y), locale));
    }
    if !props.foci.is_empty() {
        rows.push(row_spans(
            "Foci",
            "Фокусы",
            points_list_spans(&props.foci),
            locale,
        ));
    }
    if !props.vertices.is_empty() {
        rows.push(row_spans(
            "Vertices",
            "Вершины",
            points_list_spans(&props.vertices),
            locale,
        ));
    }
    if let Some(ecc) = &props.eccentricity {
        rows.push(row_expr("Eccentricity", "Эксцентриситет", ecc, locale));
    }
    if !props.asymptotes.is_empty() {
        rows.push(row_spans(
            "Asymptotes",
            "Асимптоты",
            math_list_spans(&props.asymptotes),
            locale,
        ));
    }
    if !props.directrices.is_empty() {
        rows.push(row_spans(
            "Directrices",
            "Директрисы",
            math_list_spans(&props.directrices),
            locale,
        ));
    }
    vec![section(
        "conic",
        "Conic section",
        "Коническое сечение",
        locale,
        rows,
    )]
}

fn function_sections(analysis: &FunctionAnalysis, locale: Locale) -> Vec<PropertySection> {
    let zeros_spans = if analysis.x_intercepts.is_empty() {
        vec![TextSpan::math(DisplayNode::atom(AtomKind::Const, "∅"))]
    } else {
        math_list_spans(&analysis.x_intercepts)
    };
    let mut rows = vec![
        row_text(
            "Parity",
            "Чётность",
            parity_text(analysis.parity, locale),
            locale,
        ),
        row_spans(
            "Domain",
            "Область",
            render_domain_spans(&analysis.domain, locale),
            locale,
        ),
        row_spans("Zeros", "Нули", zeros_spans, locale),
    ];
    push_function_extras(analysis, locale, &mut rows);
    vec![section(
        "function",
        "Function analysis",
        "Анализ функции",
        locale,
        rows,
    )]
}

fn push_function_extras(analysis: &FunctionAnalysis, locale: Locale, rows: &mut Vec<PropertyRow>) {
    if let Some(y_intercept) = &analysis.y_intercept {
        rows.push(row_expr("y-intercept", "В нуле", y_intercept, locale));
    }
    for asym in &analysis.asymptotes {
        rows.push(row_spans(
            "Asymptote",
            "Асимптота",
            asymptote_spans(asym, locale),
            locale,
        ));
    }
    if !analysis.critical_points.is_empty() {
        rows.push(row_spans(
            "Critical",
            "Критические",
            math_list_spans(&analysis.critical_points),
            locale,
        ));
    }
    for extremum in &analysis.extrema {
        rows.push(row_spans(
            "Extremum",
            "Экстремум",
            extremum_spans(extremum, locale),
            locale,
        ));
    }
    if !analysis.inflection_points.is_empty() {
        rows.push(row_spans(
            "Inflection",
            "Перегиб",
            math_list_spans(&analysis.inflection_points),
            locale,
        ));
    }
}

fn eigen_sections(result: &EigenResult, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![row_expr(
        "Characteristic",
        "Характеристический",
        &result.char_poly,
        locale,
    )];
    for pair in &result.pairs {
        let eq = Expr::rel(
            RelOp::Eq,
            Expr::Symbol(SymbolId::new("λ")),
            pair.eigenvalue.clone(),
        );
        let mut value_spans = vec![TextSpan::math(expr_to_display(&eq))];
        if !pair.eigenvectors.is_empty() {
            value_spans.push(TextSpan::text("; "));
            value_spans.push(TextSpan::math(DisplayNode::atom(AtomKind::Symbol, "v")));
            value_spans.push(TextSpan::text(" = "));
            for (idx, vec_coords) in pair.eigenvectors.iter().enumerate() {
                if idx > 0 {
                    value_spans.push(TextSpan::text(", "));
                }
                value_spans.push(TextSpan::math(column_vector_display(vec_coords)));
            }
        }
        rows.push(row_spans(
            "Eigenpair",
            "Собственная пара",
            value_spans,
            locale,
        ));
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
