//! M4 CLI rendering, additive to `json_out`/`json_out_m2`/`json_out_m3`.
//! Non-M4 inputs yield `None`/`"unknown"` so M1-M3 snapshots stay identical.

use math_core::ast::{
    Answer, AsymptoteKind, Completeness, ConicKind, ConvergenceVerdict, Expr, ExtremumKind,
    FuncKind, Obligation, OdeForm, Parity, SeriesTestKind, VerifyFailure,
};
use serde_json::{Value, json};

fn ej(expr: &Expr) -> Value {
    crate::json_out::expr_json(expr)
}

fn pair_json(x: &Expr, y: &Expr) -> Value {
    json!({ "x": ej(x), "y": ej(y) })
}

/// M4 function names (`factorial`, `choose`, `perm`, `re`, `im`, `conj`, `arg`).
pub fn func_name_m4(kind: FuncKind) -> &'static str {
    match kind {
        FuncKind::Factorial => "factorial",
        FuncKind::Choose => "choose",
        FuncKind::Perm => "perm",
        FuncKind::Re => "re",
        FuncKind::Im => "im",
        FuncKind::Conj => "conj",
        FuncKind::Arg => "arg",
        _ => "unknown",
    }
}

/// Serializes M4 AST nodes (`Sum`, `Matrix`, `Det`, `FuncCall`).
pub fn expr_json_m4(expr: &Expr) -> Option<Value> {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => Some(json!({
            "sum": { "body": ej(body), "var": var.as_str(), "lower": ej(lower), "upper": ej(upper) }
        })),
        Expr::Matrix(rows) => Some(json!({
            "matrix": rows.iter().map(|row| row.iter().map(ej).collect::<Vec<_>>()).collect::<Vec<_>>(),
        })),
        Expr::Det(inner) => Some(json!({ "det": ej(inner) })),
        Expr::FuncCall { name, order, args } => Some(json!({
            "func_call": { "name": name.as_str(), "order": order, "args": args.iter().map(ej).collect::<Vec<_>>() }
        })),
        _ => None,
    }
}

/// Serializes M4 answers; `None` for non-M4 answers.
pub fn answer_json_m4(answer: &Answer) -> Option<Value> {
    match answer {
        Answer::Complex(form) => Some(json!({
            "kind": "complex", "rectangular": ej(&form.rectangular), "modulus": ej(&form.modulus),
            "argument": ej(&form.argument), "polar": ej(&form.polar), "exponential": ej(&form.exponential),
        })),
        Answer::Series(value) => Some(json!({
            "kind": "series", "verdict": verdict_name(value.verdict), "test": series_test_name(value.test),
            "radius": value.radius.as_ref().map(ej), "interval": value.interval.as_ref().map(|i| i.to_string()),
            "sum": value.sum.as_ref().map(ej),
        })),
        Answer::Eigen(result) => Some(json!({
            "kind": "eigen", "char_poly": ej(&result.char_poly),
            "pairs": result.pairs.iter().map(|pair| json!({
                "eigenvalue": ej(&pair.eigenvalue), "multiplicity": pair.multiplicity,
                "eigenvectors": pair.eigenvectors.iter().map(|v| v.iter().map(ej).collect::<Vec<_>>()).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
        })),
        Answer::Conic(props) => Some(json!({
            "kind": "conic", "conic_kind": conic_name(props.kind), "canonical_eq": ej(&props.canonical_eq),
            "center": props.center.as_ref().map(|(x, y)| pair_json(x, y)),
            "rotation": props.rotation.as_ref().map(|(cos, sin)| json!({ "cos": ej(cos), "sin": ej(sin) })),
            "foci": props.foci.iter().map(|(x, y)| pair_json(x, y)).collect::<Vec<_>>(),
            "vertices": props.vertices.iter().map(|(x, y)| pair_json(x, y)).collect::<Vec<_>>(),
            "eccentricity": props.eccentricity.as_ref().map(ej),
            "asymptotes": props.asymptotes.iter().map(ej).collect::<Vec<_>>(),
            "directrices": props.directrices.iter().map(ej).collect::<Vec<_>>(),
        })),
        Answer::FunctionAnalysis(analysis) => Some(json!({
            "kind": "function_analysis", "var": analysis.var.as_str(),
            "domain": crate::json_out::domain_json(&analysis.domain),
            "x_intercepts": analysis.x_intercepts.iter().map(ej).collect::<Vec<_>>(),
            "y_intercept": analysis.y_intercept.as_ref().map(ej), "parity": parity_name(analysis.parity),
            "asymptotes": analysis.asymptotes.iter().map(|item| {
                json!({ "kind": asymptote_kind_name(item.kind), "expr": ej(&item.expr) })
            }).collect::<Vec<_>>(),
            "critical_points": analysis.critical_points.iter().map(ej).collect::<Vec<_>>(),
            "extrema": analysis.extrema.iter().map(|item| {
                json!({ "kind": extremum_kind_name(item.kind), "x": ej(&item.x), "y": ej(&item.y) })
            }).collect::<Vec<_>>(),
            "inflection_points": analysis.inflection_points.iter().map(ej).collect::<Vec<_>>(),
            "graph_segments": analysis.graph_samples.len(),
            "graph_samples": analysis.graph_samples.iter().map(Vec::len).sum::<usize>(),
        })),
        Answer::Ode(solution) => Some(json!({
            "kind": "ode", "dependent_var": solution.dependent_var.as_str(),
            "independent_var": solution.independent_var.as_str(), "form": ode_form_name(solution.form),
            "relation": ej(&solution.relation),
            "constants": solution.constants.iter().map(|name| name.as_str()).collect::<Vec<_>>(),
            "singular_solutions": solution.singular_solutions.iter().map(ej).collect::<Vec<_>>(),
            "excluded_values": solution.excluded_values.iter().map(ej).collect::<Vec<_>>(),
            "completeness": completeness_name(solution.completeness),
        })),
        _ => None,
    }
}

/// One-line EN text for M4 answers; `None` for non-M4 answers.
pub fn answer_text_m4(answer: &Answer) -> Option<String> {
    match answer {
        Answer::Complex(form) => Some(complex_text(form)),
        Answer::Series(value) => Some(series_text(value)),
        Answer::Eigen(result) => Some(eigen_text(result)),
        Answer::Conic(props) => Some(conic_text(props)),
        Answer::FunctionAnalysis(analysis) => Some(function_text(analysis)),
        Answer::Ode(solution) => Some(ode_text(solution)),
        _ => None,
    }
}

fn complex_text(form: &math_core::ast::ComplexForm) -> String {
    format!(
        "rectangular: {}, modulus: {}, argument: {}, polar: {}, exponential: {}",
        form.rectangular, form.modulus, form.argument, form.polar, form.exponential,
    )
}

fn series_text(value: &math_core::ast::SeriesConvergence) -> String {
    let mut parts = vec![
        format!("verdict: {}", verdict_name(value.verdict)),
        format!("test: {}", series_test_name(value.test)),
    ];
    if let Some(radius) = &value.radius {
        parts.push(format!("radius: {radius}"));
    }
    if let Some(interval) = &value.interval {
        parts.push(format!("interval: {interval}"));
    }
    if let Some(sum) = &value.sum {
        parts.push(format!("sum: {sum}"));
    }
    parts.join(", ")
}

fn eigen_text(result: &math_core::ast::EigenResult) -> String {
    let pairs = result
        .pairs
        .iter()
        .map(|pair| format!("{} (x{})", pair.eigenvalue, pair.multiplicity))
        .collect::<Vec<_>>()
        .join(", ");
    format!("char_poly: {}; pairs: {pairs}", result.char_poly)
}

fn conic_text(props: &math_core::ast::ConicProperties) -> String {
    let mut parts = vec![
        format!("kind: {}", conic_name(props.kind)),
        format!("canonical: {}", props.canonical_eq),
    ];
    if let Some((x, y)) = &props.center {
        parts.push(format!("center: ({x}, {y})"));
    }
    if !props.foci.is_empty() {
        parts.push(format!("foci: {}", points_joined(&props.foci)));
    }
    parts.join(", ")
}

fn function_text(analysis: &math_core::ast::FunctionAnalysis) -> String {
    let samples: usize = analysis.graph_samples.iter().map(Vec::len).sum();
    format!(
        "var: {}, parity: {}, critical: [{}], extrema: {}, samples: {samples}",
        analysis.var,
        parity_name(analysis.parity),
        exprs_joined(&analysis.critical_points),
        analysis.extrema.len(),
    )
}

fn ode_text(solution: &math_core::ast::OdeSolution) -> String {
    let mut parts = vec![
        format!("form: {}", ode_form_name(solution.form)),
        format!("relation: {}", solution.relation),
        format!("completeness: {}", completeness_name(solution.completeness)),
    ];
    if !solution.singular_solutions.is_empty() {
        parts.push(format!(
            "singular: {}",
            exprs_joined(&solution.singular_solutions)
        ));
    }
    if !solution.excluded_values.is_empty() {
        parts.push(format!(
            "excluded: {}",
            exprs_joined(&solution.excluded_values)
        ));
    }
    parts.join(", ")
}

fn points_joined(items: &[(Expr, Expr)]) -> String {
    items
        .iter()
        .map(|(x, y)| format!("({x}, {y})"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn exprs_joined(items: &[Expr]) -> String {
    items
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

/// M4 obligation names; `"unknown"` for non-M4 obligations.
pub fn obligation_name_m4(obligation: &Obligation) -> &'static str {
    match obligation {
        Obligation::ComplexIdentity { .. } => "complex_identity",
        Obligation::CombinatoricsCheck => "combinatorics_check",
        Obligation::MatrixCheck { .. } => "matrix_check",
        Obligation::SeriesCheck { .. } => "series_check",
        Obligation::ConicCheck => "conic_check",
        Obligation::FunctionAnalysisCheck => "function_analysis_check",
        Obligation::OdeCheck { .. } => "ode_check",
        _ => "unknown",
    }
}

/// M4 obligation payloads; `None` for non-M4 obligations.
pub fn obligation_json_m4(obligation: &Obligation) -> Option<Value> {
    match obligation {
        Obligation::ComplexIdentity { check_polar } => {
            Some(json!({ "kind": "complex_identity", "check_polar": check_polar }))
        }
        Obligation::CombinatoricsCheck => Some(json!({ "kind": "combinatorics_check" })),
        Obligation::MatrixCheck { kind } => {
            Some(json!({ "kind": "matrix_check", "check": format!("{kind:?}") }))
        }
        Obligation::SeriesCheck { kind } => {
            Some(json!({ "kind": "series_check", "check": format!("{kind:?}") }))
        }
        Obligation::ConicCheck => Some(json!({ "kind": "conic_check" })),
        Obligation::FunctionAnalysisCheck => Some(json!({ "kind": "function_analysis_check" })),
        Obligation::OdeCheck { form } => {
            Some(json!({ "kind": "ode_check", "form": ode_form_name(*form) }))
        }
        _ => None,
    }
}

/// M4 failure payloads; `None` for non-M4 failures.
pub fn failure_json_m4(failure: &VerifyFailure) -> Option<Value> {
    match failure {
        VerifyFailure::ComplexMismatch => Some(json!({ "kind": "complex_mismatch" })),
        VerifyFailure::CombinatoricsMismatch => Some(json!({ "kind": "combinatorics_mismatch" })),
        VerifyFailure::MatrixMismatch => Some(json!({ "kind": "matrix_mismatch" })),
        VerifyFailure::SeriesMismatch => Some(json!({ "kind": "series_mismatch" })),
        VerifyFailure::ConicMismatch => Some(json!({ "kind": "conic_mismatch" })),
        VerifyFailure::FunctionAnalysisMismatch => {
            Some(json!({ "kind": "function_analysis_mismatch" }))
        }
        VerifyFailure::OdeMismatch => Some(json!({ "kind": "ode_mismatch" })),
        VerifyFailure::OdeIvpMismatch => Some(json!({ "kind": "ode_ivp_mismatch" })),
        _ => None,
    }
}

fn verdict_name(verdict: ConvergenceVerdict) -> &'static str {
    match verdict {
        ConvergenceVerdict::ConvergesAbsolutely => "converges_absolutely",
        ConvergenceVerdict::ConvergesConditionally => "converges_conditionally",
        ConvergenceVerdict::Diverges => "diverges",
        _ => "unknown",
    }
}

fn series_test_name(test: SeriesTestKind) -> &'static str {
    match test {
        SeriesTestKind::DirectFinite => "direct_finite",
        SeriesTestKind::Telescoping => "telescoping",
        SeriesTestKind::Geometric => "geometric",
        SeriesTestKind::PSeries => "p_series",
        SeriesTestKind::NthTermDivergence => "nth_term_divergence",
        SeriesTestKind::RatioTest => "ratio_test",
        SeriesTestKind::RootTest => "root_test",
        SeriesTestKind::AlternatingLeibniz => "alternating_leibniz",
        SeriesTestKind::LimitComparison => "limit_comparison",
        _ => "unknown",
    }
}

fn conic_name(kind: ConicKind) -> &'static str {
    match kind {
        ConicKind::Circle => "circle",
        ConicKind::Ellipse => "ellipse",
        ConicKind::Parabola => "parabola",
        ConicKind::Hyperbola => "hyperbola",
        ConicKind::DegeneratePoint => "degenerate_point",
        ConicKind::DegenerateLines => "degenerate_lines",
        ConicKind::DegenerateEmpty => "degenerate_empty",
        _ => "unknown",
    }
}

fn parity_name(parity: Parity) -> &'static str {
    match parity {
        Parity::Even => "even",
        Parity::Odd => "odd",
        Parity::Neither => "neither",
        _ => "unknown",
    }
}

fn asymptote_kind_name(kind: AsymptoteKind) -> &'static str {
    match kind {
        AsymptoteKind::Vertical => "vertical",
        AsymptoteKind::Horizontal => "horizontal",
        AsymptoteKind::Oblique => "oblique",
        _ => "unknown",
    }
}

fn extremum_kind_name(kind: ExtremumKind) -> &'static str {
    match kind {
        ExtremumKind::LocalMin => "local_min",
        ExtremumKind::LocalMax => "local_max",
        _ => "unknown",
    }
}

fn ode_form_name(form: OdeForm) -> &'static str {
    match form {
        OdeForm::Explicit => "explicit",
        OdeForm::Implicit => "implicit",
        OdeForm::Particular => "particular",
        _ => "unknown",
    }
}

fn completeness_name(completeness: Completeness) -> &'static str {
    crate::json_out::completeness_name(completeness)
}
