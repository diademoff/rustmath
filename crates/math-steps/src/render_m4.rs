//! Localized M4 final-answer rendering (RU + EN).
//!
//! Additive to `render.rs`: every function here returns `None` for non-M4
//! answers so M1-M3 rendering stays byte-identical. Numeric series
//! limits are never worded as proved.

use crate::render_m4_text::{
    asymptote_text, completeness_text, conic_kind_text, extremum_text, ode_form_text, parity_text,
    series_test_text, verdict_text,
};
use crate::{Locale, catalog::Catalog};
use math_core::{
    Answer, ComplexForm, Confidence, ConicProperties, EigenResult, Expr, FunctionAnalysis,
    OdeSolution, SeriesConvergence,
};

/// Formats two inline-capture templates and picks the active locale.
macro_rules! bilingual {
    ($locale:expr, $en:literal, $ru:literal $(, $args:expr)*) => {
        match $locale {
            Locale::En => format!($en $(, $args)*),
            Locale::Ru => format!($ru $(, $args)*),
        }
    };
}

/// Renders M4 answers; `None` for non-M4 answers.
pub(crate) fn render_answer_m4(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> Option<String> {
    match answer {
        Answer::Complex(form) => Some(render_complex(form, catalog, locale)),
        Answer::Series(value) => Some(render_series(value, catalog, locale, confidence)),
        Answer::Eigen(result) => Some(render_eigen(result, catalog, locale)),
        Answer::Conic(props) => Some(render_conic(props, catalog, locale)),
        Answer::FunctionAnalysis(analysis) => Some(render_function(analysis, catalog, locale)),
        Answer::Ode(solution) => Some(render_ode(solution, catalog, locale)),
        _ => None,
    }
}

fn label(catalog: &Catalog, key: &str, locale: Locale) -> String {
    catalog
        .render(key, &[], locale)
        .unwrap_or_else(|_| key.to_owned())
}

fn exprs(items: &[Expr]) -> String {
    items
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn points(items: &[(Expr, Expr)]) -> String {
    items
        .iter()
        .map(|(x, y)| format!("({x}, {y})"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_complex(form: &ComplexForm, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_complex", locale);
    let (modulus, argument, polar, exponential) = match locale {
        Locale::En => ("modulus", "argument", "polar", "exponential"),
        Locale::Ru => ("модуль", "аргумент", "полярная", "показательная"),
    };
    format!(
        "{head}: {} ({modulus} {}, {argument} {}; {polar} {}; {exponential} {})",
        form.rectangular, form.modulus, form.argument, form.polar, form.exponential,
    )
}

fn render_series(
    value: &SeriesConvergence,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> String {
    let head = label(catalog, "answer_series", locale);
    let mut parts = vec![
        verdict_text(value.verdict, locale),
        series_test_text(value.test, locale),
    ];
    if let Some(radius) = &value.radius {
        parts.push(bilingual!(locale, "radius {radius}", "радиус {radius}"));
    }
    if let Some(interval) = &value.interval {
        parts.push(format!("{interval}"));
    }
    if let Some(sum) = &value.sum {
        parts.push(bilingual!(locale, "sum {sum}", "сумма {sum}"));
    }
    if confidence == Confidence::Numeric {
        parts.push(bilingual!(
            locale,
            "numerically checked",
            "проверено численно"
        ));
    }
    format!("{head}: {}", parts.join("; "))
}

fn render_eigen(result: &EigenResult, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_eigen", locale);
    let pairs = result.pairs.iter().map(|pair| {
        let vectors = pair
            .eigenvectors
            .iter()
            .map(|v| format!("[{}]", exprs(v)))
            .collect::<Vec<_>>();
        let vectors = vectors.join(", ");
        bilingual!(
            locale,
            "eigenvalue {} (multiplicity {}; vectors {vectors})",
            "собственное значение {} (кратность {}; векторы {vectors})",
            pair.eigenvalue,
            pair.multiplicity
        )
    });
    let pairs = pairs.collect::<Vec<_>>().join("; ");
    let char_poly = &result.char_poly;
    bilingual!(
        locale,
        "{head}: char_poly {char_poly}; {pairs}",
        "{head}: хар. многочлен {char_poly}; {pairs}"
    )
}

fn render_conic(props: &ConicProperties, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_conic", locale);
    let mut parts = vec![
        conic_kind_text(props.kind, locale),
        props.canonical_eq.to_string(),
    ];
    if let Some((x, y)) = &props.center {
        parts.push(bilingual!(locale, "center ({x}, {y})", "центр ({x}, {y})"));
    }
    if let Some((cos, sin)) = &props.rotation {
        parts.push(bilingual!(
            locale,
            "rotation (cos {cos}, sin {sin})",
            "поворот (cos {cos}, sin {sin})"
        ));
    }
    if !props.foci.is_empty() {
        let foci = points(&props.foci);
        parts.push(bilingual!(locale, "foci {foci}", "фокусы {foci}"));
    }
    if !props.vertices.is_empty() {
        let vertices = points(&props.vertices);
        parts.push(bilingual!(
            locale,
            "vertices {vertices}",
            "вершины {vertices}"
        ));
    }
    if let Some(eccentricity) = &props.eccentricity {
        parts.push(bilingual!(
            locale,
            "eccentricity {eccentricity}",
            "эксцентриситет {eccentricity}"
        ));
    }
    if !props.asymptotes.is_empty() {
        let items = exprs(&props.asymptotes);
        parts.push(bilingual!(
            locale,
            "asymptotes {items}",
            "асимптоты {items}"
        ));
    }
    if !props.directrices.is_empty() {
        let items = exprs(&props.directrices);
        parts.push(bilingual!(
            locale,
            "directrices {items}",
            "директрисы {items}"
        ));
    }
    format!("{head}: {}", parts.join("; "))
}

fn render_function(analysis: &FunctionAnalysis, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_function_analysis", locale);
    let var = &analysis.var;
    let mut parts = vec![
        bilingual!(locale, "function of {var}", "функция от {var}"),
        parity_text(analysis.parity, locale),
    ];
    let intercepts = exprs(&analysis.x_intercepts);
    parts.push(bilingual!(
        locale,
        "x-intercepts [{intercepts}]",
        "нули [{intercepts}]"
    ));
    let origin = analysis
        .y_intercept
        .as_ref()
        .map_or("none".into(), ToString::to_string);
    parts.push(bilingual!(
        locale,
        "y-intercept {origin}",
        "значение в нуле {origin}"
    ));
    for item in &analysis.asymptotes {
        parts.push(asymptote_text(item, locale));
    }
    if !analysis.critical_points.is_empty() {
        let items = exprs(&analysis.critical_points);
        parts.push(bilingual!(
            locale,
            "critical points {items}",
            "критические точки {items}"
        ));
    }
    for item in &analysis.extrema {
        parts.push(extremum_text(item, locale));
    }
    if !analysis.inflection_points.is_empty() {
        let items = exprs(&analysis.inflection_points);
        parts.push(bilingual!(
            locale,
            "inflection points {items}",
            "точки перегиба {items}"
        ));
    }
    let total: usize = analysis.graph_samples.iter().map(Vec::len).sum();
    parts.push(bilingual!(
        locale,
        "graph samples {total}",
        "точек графика {total}"
    ));
    format!("{head}: {}", parts.join("; "))
}

fn render_ode(solution: &OdeSolution, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_ode", locale);
    let mut parts = vec![
        ode_form_text(solution.form, locale),
        solution.relation.to_string(),
    ];
    parts.push(completeness_text(solution.completeness, locale));
    if !solution.constants.is_empty() {
        let names = solution
            .constants
            .iter()
            .map(|n| n.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        parts.push(bilingual!(locale, "constants {names}", "константы {names}"));
    }
    if !solution.singular_solutions.is_empty() {
        let items = exprs(&solution.singular_solutions);
        parts.push(bilingual!(
            locale,
            "singular solutions {items}",
            "особые решения {items}"
        ));
    }
    if !solution.excluded_values.is_empty() {
        let items = exprs(&solution.excluded_values);
        parts.push(bilingual!(
            locale,
            "excluded values {items}",
            "исключённые значения {items}"
        ));
    }
    format!("{head}: {}", parts.join("; "))
}
