//! Wire encoding for M4 expression nodes and answer shapes.

use math_core::ast::{
    Answer, AsymptoteKind, Completeness, ConicKind, ConicProperties, ConvergenceVerdict, Domain,
    Expr, ExtremumKind, FunctionAnalysis, OdeForm, OdeSolution, Parity, SeriesConvergence,
    SeriesTestKind, SymbolId,
};
use serde_json::{Value, json};

use crate::OracleError;
use crate::encode::{base_name, constraint_json, interval_json, wire, wire_all};

/// Encodes an M4-only expression node.
pub(crate) fn wire_expr(expr: &Expr) -> Result<Value, OracleError> {
    Ok(match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => json!({
            "sum": {
                "body": wire(body)?,
                "var": var.as_str(),
                "lower": wire(lower)?,
                "upper": wire(upper)?,
            }
        }),
        Expr::Matrix(rows) => {
            let rows = rows
                .iter()
                .map(|row| wire_all(row))
                .collect::<Result<Vec<Vec<Value>>, OracleError>>()?;
            json!({ "matrix": rows })
        }
        Expr::Det(inner) => json!({ "det": wire(inner)? }),
        Expr::FuncCall { name, order, args } => json!({
            "func_call": {
                "name": name.as_str(),
                "order": order,
                "args": wire_all(args)?,
            }
        }),
        _ => return Err(OracleError::Encode("non-M4 expression node".to_owned())),
    })
}

/// Encodes an M4-only answer shape.
pub(crate) fn wire_answer_m4(answer: &Answer) -> Result<Value, OracleError> {
    Ok(match answer {
        Answer::Complex(form) => json!({
            "kind": "complex",
            "rectangular": wire(&form.rectangular)?,
            "modulus": wire(&form.modulus)?,
            "argument": wire(&form.argument)?,
            "polar": wire(&form.polar)?,
            "exponential": wire(&form.exponential)?,
        }),
        Answer::Series(series) => wire_series(series)?,
        Answer::Eigen(eigen) => json!({
            "kind": "eigen",
            "char_poly": wire(&eigen.char_poly)?,
            "pairs": eigen
                .pairs
                .iter()
                .map(|pair| {
                    Ok(json!({
                        "eigenvalue": wire(&pair.eigenvalue)?,
                        "multiplicity": pair.multiplicity,
                        "eigenvectors": pair
                            .eigenvectors
                            .iter()
                            .map(|vector| wire_all(vector))
                            .collect::<Result<Vec<Vec<Value>>, OracleError>>()?,
                    }))
                })
                .collect::<Result<Vec<Value>, OracleError>>()?,
        }),
        Answer::Conic(conic) => wire_conic(conic)?,
        Answer::FunctionAnalysis(analysis) => wire_function_analysis(analysis)?,
        Answer::Ode(ode) => wire_ode(ode)?,
        _ => return Err(OracleError::Encode("non-M4 answer variant".to_owned())),
    })
}

fn wire_series(series: &SeriesConvergence) -> Result<Value, OracleError> {
    Ok(json!({
        "kind": "series",
        "verdict": verdict_name(series.verdict),
        "test": test_name(series.test),
        "radius": series.radius.as_ref().map(wire).transpose()?,
        "interval": series.interval.as_ref().map(interval_json).transpose()?,
        "sum": series.sum.as_ref().map(wire).transpose()?,
    }))
}

fn wire_conic(conic: &ConicProperties) -> Result<Value, OracleError> {
    Ok(json!({
        "kind": "conic",
        "conic_kind": conic_kind_name(conic.kind),
        "canonical_eq": wire(&conic.canonical_eq)?,
        "center": conic
            .center
            .as_ref()
            .map(|(x, y)| Ok::<Value, OracleError>(json!({ "x": wire(x)?, "y": wire(y)? })))
            .transpose()?,
        "rotation": conic
            .rotation
            .as_ref()
            .map(|(cos, sin)| Ok::<Value, OracleError>(json!({
                "cos": wire(cos)?,
                "sin": wire(sin)?,
            })))
            .transpose()?,
        "foci": points(&conic.foci)?,
        "vertices": points(&conic.vertices)?,
        "eccentricity": conic.eccentricity.as_ref().map(wire).transpose()?,
        "asymptotes": wire_all(&conic.asymptotes)?,
        "directrices": wire_all(&conic.directrices)?,
    }))
}

fn points(items: &[(Expr, Expr)]) -> Result<Vec<Value>, OracleError> {
    items
        .iter()
        .map(|(x, y)| Ok(json!({ "x": wire(x)?, "y": wire(y)? })))
        .collect()
}

fn wire_function_analysis(analysis: &FunctionAnalysis) -> Result<Value, OracleError> {
    Ok(json!({
        "kind": "function_analysis",
        "var": analysis.var.as_str(),
        "domain": wire_domain(&analysis.domain)?,
        "x_intercepts": wire_all(&analysis.x_intercepts)?,
        "y_intercept": analysis.y_intercept.as_ref().map(wire).transpose()?,
        "parity": parity_name(analysis.parity),
        "asymptotes": analysis
            .asymptotes
            .iter()
            .map(|asymptote| Ok::<Value, OracleError>(json!({
                "kind": asymptote_kind_name(asymptote.kind),
                "expr": wire(&asymptote.expr)?,
            })))
            .collect::<Result<Vec<Value>, OracleError>>()?,
        "critical_points": wire_all(&analysis.critical_points)?,
        "extrema": analysis
            .extrema
            .iter()
            .map(|item| Ok::<Value, OracleError>(json!({
                "kind": extremum_kind_name(item.kind),
                "x": wire(&item.x)?,
                "y": wire(&item.y)?,
            })))
            .collect::<Result<Vec<Value>, OracleError>>()?,
        "inflection_points": wire_all(&analysis.inflection_points)?,
        "graph_samples": analysis.graph_samples,
    }))
}

fn wire_domain(domain: &Domain) -> Result<Value, OracleError> {
    Ok(json!({
        "base_set": base_name(domain.base_set),
        "constraints": domain
            .constraints
            .iter()
            .map(constraint_json)
            .collect::<Result<Vec<Value>, OracleError>>()?,
    }))
}

fn wire_ode(ode: &OdeSolution) -> Result<Value, OracleError> {
    Ok(json!({
        "kind": "ode",
        "dependent_var": ode.dependent_var.as_str(),
        "independent_var": ode.independent_var.as_str(),
        "form": ode_form_name(ode.form),
        "relation": wire(&ode.relation)?,
        "constants": symbols(&ode.constants),
        "singular_solutions": wire_all(&ode.singular_solutions)?,
        "excluded_values": wire_all(&ode.excluded_values)?,
        "completeness": completeness_name(ode.completeness),
    }))
}

fn symbols(names: &[SymbolId]) -> Vec<&str> {
    names.iter().map(SymbolId::as_str).collect()
}

fn verdict_name(value: ConvergenceVerdict) -> &'static str {
    match value {
        ConvergenceVerdict::ConvergesAbsolutely => "converges_absolutely",
        ConvergenceVerdict::ConvergesConditionally => "converges_conditionally",
        ConvergenceVerdict::Diverges => "diverges",
        _ => "unknown",
    }
}

fn test_name(value: SeriesTestKind) -> &'static str {
    match value {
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

fn conic_kind_name(value: ConicKind) -> &'static str {
    match value {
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

fn parity_name(value: Parity) -> &'static str {
    match value {
        Parity::Even => "even",
        Parity::Odd => "odd",
        Parity::Neither => "neither",
        _ => "unknown",
    }
}

fn asymptote_kind_name(value: AsymptoteKind) -> &'static str {
    match value {
        AsymptoteKind::Vertical => "vertical",
        AsymptoteKind::Horizontal => "horizontal",
        AsymptoteKind::Oblique => "oblique",
        _ => "unknown",
    }
}

fn extremum_kind_name(value: ExtremumKind) -> &'static str {
    match value {
        ExtremumKind::LocalMin => "local_min",
        ExtremumKind::LocalMax => "local_max",
        _ => "unknown",
    }
}

fn ode_form_name(value: OdeForm) -> &'static str {
    match value {
        OdeForm::Explicit => "explicit",
        OdeForm::Implicit => "implicit",
        OdeForm::Particular => "particular",
        _ => "unknown",
    }
}

fn completeness_name(value: Completeness) -> &'static str {
    match value {
        Completeness::Complete => "complete",
        Completeness::SoundOnly => "sound_only",
        _ => "unknown",
    }
}
