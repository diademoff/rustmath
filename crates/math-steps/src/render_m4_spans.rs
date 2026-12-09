//! Localized TeX span rendering for M4 answers and property rows.

#![forbid(unsafe_code)]

use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, expr_to_display, interval_set_to_display,
};
use math_core::{
    Answer, Asymptote, AsymptoteKind, ComplexForm, Confidence, ConicProperties, EigenResult, Expr,
    Extremum, ExtremumKind, FunctionAnalysis, OdeSolution, RelOp, SeriesConvergence, SymbolId,
};

use crate::card::{Locale, TextSpan};
use crate::catalog::Catalog;
use crate::render_m4_text::{
    completeness_text, conic_kind_text, ode_form_text, parity_text, series_test_text, verdict_text,
};
use crate::render_spans::localized;

/// Renders M4 answers as mixed localized prose and 2D TeX math spans.
pub(crate) fn render_answer_m4_spans(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> Option<Vec<TextSpan>> {
    match answer {
        Answer::Complex(form) => Some(complex_spans(form, locale)),
        Answer::Series(value) => Some(series_spans(value, locale, confidence)),
        Answer::Eigen(result) => Some(eigen_spans(result, locale)),
        Answer::Conic(props) => Some(conic_spans(props, locale)),
        Answer::FunctionAnalysis(analysis) => Some(function_spans(analysis, catalog, locale)),
        Answer::Ode(solution) => Some(ode_spans(solution, locale)),
        _ => None,
    }
}

pub(crate) fn point_spans(x: &Expr, y: &Expr) -> Vec<TextSpan> {
    vec![
        TextSpan::text("("),
        TextSpan::math(expr_to_display(x)),
        TextSpan::text(", "),
        TextSpan::math(expr_to_display(y)),
        TextSpan::text(")"),
    ]
}

pub(crate) fn points_list_spans(items: &[(Expr, Expr)]) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (idx, (x, y)) in items.iter().enumerate() {
        if idx > 0 {
            spans.push(TextSpan::text(", "));
        }
        spans.extend(point_spans(x, y));
    }
    spans
}

pub(crate) fn math_list_spans(items: &[Expr]) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            spans.push(TextSpan::text(", "));
        }
        spans.push(TextSpan::math(expr_to_display(item)));
    }
    spans
}

pub(crate) fn asymptote_spans(item: &Asymptote, locale: Locale) -> Vec<TextSpan> {
    let (en, ru) = match item.kind {
        AsymptoteKind::Vertical => ("vertical ", "вертикальная "),
        AsymptoteKind::Horizontal => ("horizontal ", "горизонтальная "),
        AsymptoteKind::Oblique => ("oblique ", "наклонная "),
        _ => ("", ""),
    };
    vec![
        TextSpan::text(localized(locale, en, ru)),
        TextSpan::math(expr_to_display(&item.expr)),
    ]
}

pub(crate) fn extremum_spans(item: &Extremum, locale: Locale) -> Vec<TextSpan> {
    let (en, ru) = match item.kind {
        ExtremumKind::LocalMin => ("local min at ", "локальный минимум в "),
        ExtremumKind::LocalMax => ("local max at ", "локальный максимум в "),
        _ => ("extremum at ", "экстремум в "),
    };
    let mut spans = vec![TextSpan::text(localized(locale, en, ru))];
    spans.extend(point_spans(&item.x, &item.y));
    spans
}

pub(crate) fn column_vector_display(values: &[Expr]) -> DisplayNode {
    let rows = values.iter().map(|v| vec![expr_to_display(v)]).collect();
    DisplayNode::new(DisplayNodeKind::Matrix {
        delim: math_core::display_ast::MatrixDelim::Bracket,
        rows,
        augmented_col: None,
    })
}

fn complex_spans(form: &ComplexForm, locale: Locale) -> Vec<TextSpan> {
    let (mod_lbl, arg_lbl) = match locale {
        Locale::En => ("; modulus ", ", argument "),
        Locale::Ru => ("; модуль ", ", аргумент "),
    };
    vec![
        TextSpan::math(expr_to_display(&form.rectangular)),
        TextSpan::text(mod_lbl),
        TextSpan::math(expr_to_display(&form.modulus)),
        TextSpan::text(arg_lbl),
        TextSpan::math(expr_to_display(&form.argument)),
    ]
}

fn series_spans(
    value: &SeriesConvergence,
    locale: Locale,
    confidence: Confidence,
) -> Vec<TextSpan> {
    let mut spans = vec![TextSpan::text(format!(
        "{}; {}",
        verdict_text(value.verdict, locale),
        series_test_text(value.test, locale),
    ))];
    if let Some(radius) = &value.radius {
        spans.push(TextSpan::text("; "));
        let eq = Expr::rel(RelOp::Eq, Expr::Symbol(SymbolId::new("R")), radius.clone());
        spans.push(TextSpan::math(expr_to_display(&eq)));
    }
    if let Some(interval) = &value.interval {
        spans.push(TextSpan::text("; "));
        spans.push(TextSpan::math(interval_set_to_display(
            std::slice::from_ref(interval),
        )));
    }
    if let Some(sum) = &value.sum {
        spans.push(TextSpan::text(localized(locale, "; sum ", "; сумма ")));
        spans.push(TextSpan::math(expr_to_display(sum)));
    }
    if confidence == Confidence::Numeric {
        spans.push(TextSpan::text(localized(
            locale,
            "; numerically checked",
            "; проверено численно",
        )));
    }
    spans
}

fn eigen_spans(result: &EigenResult, locale: Locale) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (idx, pair) in result.pairs.iter().enumerate() {
        if idx > 0 {
            spans.push(TextSpan::text("; "));
        }
        let eq = Expr::rel(
            RelOp::Eq,
            Expr::Symbol(SymbolId::new("λ")),
            pair.eigenvalue.clone(),
        );
        spans.push(TextSpan::math(expr_to_display(&eq)));
        if pair.multiplicity > 1 {
            let mult = match locale {
                Locale::En => format!(" (multiplicity {})", pair.multiplicity),
                Locale::Ru => format!(" (кратность {})", pair.multiplicity),
            };
            spans.push(TextSpan::text(mult));
        }
    }
    if spans.is_empty() {
        spans.push(TextSpan::math(expr_to_display(&result.char_poly)));
    }
    spans
}

fn conic_spans(props: &ConicProperties, locale: Locale) -> Vec<TextSpan> {
    let mut spans = vec![
        TextSpan::text(format!("{}: ", conic_kind_text(props.kind, locale))),
        TextSpan::math(expr_to_display(&props.canonical_eq)),
    ];
    if let Some((x, y)) = &props.center {
        spans.push(TextSpan::text(localized(locale, "; center ", "; центр ")));
        spans.extend(point_spans(x, y));
    }
    if let Some(ecc) = &props.eccentricity {
        spans.push(TextSpan::text("; "));
        let eq = Expr::rel(RelOp::Eq, Expr::Symbol(SymbolId::new("e")), ecc.clone());
        spans.push(TextSpan::math(expr_to_display(&eq)));
    }
    spans
}

fn function_spans(analysis: &FunctionAnalysis, catalog: &Catalog, locale: Locale) -> Vec<TextSpan> {
    let head = catalog
        .render("answer_function_analysis", &[], locale)
        .unwrap_or_else(|_| localized(locale, "Function analysis", "Анализ функции"));
    let mut spans = vec![
        TextSpan::text(format!("{head} (")),
        TextSpan::math(DisplayNode::atom(AtomKind::Symbol, analysis.var.as_str())),
        TextSpan::text(format!("): {}", parity_text(analysis.parity, locale))),
    ];
    if !analysis.x_intercepts.is_empty() {
        spans.push(TextSpan::text(localized(locale, "; zeros ", "; нули ")));
        spans.extend(math_list_spans(&analysis.x_intercepts));
    }
    if let Some(y_int) = &analysis.y_intercept {
        spans.push(TextSpan::text("; "));
        let eq = Expr::rel(RelOp::Eq, Expr::Symbol(SymbolId::new("y_0")), y_int.clone());
        spans.push(TextSpan::math(expr_to_display(&eq)));
    }
    for asym in &analysis.asymptotes {
        spans.push(TextSpan::text("; "));
        spans.extend(asymptote_spans(asym, locale));
    }
    spans
}

fn ode_spans(solution: &OdeSolution, locale: Locale) -> Vec<TextSpan> {
    let mut spans = vec![
        TextSpan::text(format!("{}: ", ode_form_text(solution.form, locale))),
        TextSpan::math(expr_to_display(&solution.relation)),
        TextSpan::text(format!(
            " ({})",
            completeness_text(solution.completeness, locale)
        )),
    ];
    if !solution.singular_solutions.is_empty() {
        spans.push(TextSpan::text(localized(
            locale,
            "; singular: ",
            "; особые: ",
        )));
        spans.extend(math_list_spans(&solution.singular_solutions));
    }
    if !solution.excluded_values.is_empty() {
        spans.push(TextSpan::text(localized(
            locale,
            "; excluded: ",
            "; исключены: ",
        )));
        spans.extend(math_list_spans(&solution.excluded_values));
    }
    spans
}
