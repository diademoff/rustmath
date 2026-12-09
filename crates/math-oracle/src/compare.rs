//! Corpus decoding, case solving and report comparison.

use math_core::ast::{AnalysisMode, Confidence, Expr, MethodId, Opts, SymbolId};
use math_core::{parse_protocol, solve_with_report, to_expr_for_solve};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::encode;
use crate::{CaseDisagreement, OracleError, OracleSummary};

/// One curated corpus entry.
#[derive(Clone, Debug, Deserialize, serde::Serialize)]
pub struct CorpusCase {
    /// Stable case identifier.
    pub id: String,
    /// Topic tag used for reporting.
    pub topic: String,
    /// Keyboard-protocol input.
    pub input: String,
    /// Optional explicit target variable.
    #[serde(default)]
    pub target_var: Option<String>,
    /// Optional explicit system unknowns.
    #[serde(default)]
    pub system_vars: Option<Vec<String>>,
    /// Optional geometric area mode (`∫ |f| dx`).
    #[serde(default)]
    pub area_mode: bool,
    /// Optional explicit derivative order.
    #[serde(default)]
    pub deriv_order: Option<u8>,
    /// Enables M4 complex arithmetic and complex polynomial roots.
    #[serde(default)]
    pub allow_complex: bool,
    /// Optional M4 analysis pipeline (`conic_section`, `function_properties`, `complex_polar`).
    #[serde(default)]
    pub analysis_mode: Option<String>,
    /// Optional forced method identifier.
    #[serde(default)]
    pub method: Option<String>,
}

/// Curated corpus file.
#[derive(Clone, Debug, Deserialize)]
pub struct Corpus {
    /// All cases to run.
    pub cases: Vec<CorpusCase>,
}

pub(crate) fn build_request(corpus: &Corpus) -> Result<Value, OracleError> {
    let mut cases = Vec::with_capacity(corpus.cases.len());
    for case in &corpus.cases {
        cases.push(solve_case(case)?);
    }
    Ok(json!({ "cases": cases }))
}

fn options(case: &CorpusCase) -> Result<Opts, OracleError> {
    let mut opts = Opts::new();
    if let Some(name) = &case.target_var {
        opts = opts.with_target_var(SymbolId::new(name));
    }
    if let Some(names) = &case.system_vars {
        opts = opts.with_system_vars(names.iter().map(SymbolId::new).collect());
    }
    if case.area_mode {
        opts = opts.with_area_mode(true);
    }
    if let Some(order) = case.deriv_order {
        opts = opts.with_deriv_order(order);
    }
    if case.allow_complex {
        opts = opts.with_allow_complex(true);
    }
    if let Some(mode) = &case.analysis_mode {
        let mode = match mode.as_str() {
            "conic_section" => AnalysisMode::ConicSection,
            "function_properties" => AnalysisMode::FunctionProperties,
            "complex_polar" => AnalysisMode::ComplexPolar,
            other => {
                return Err(OracleError::InvalidCorpus(format!(
                    "case {}: unknown analysis_mode {other}",
                    case.id
                )));
            }
        };
        opts = opts.with_analysis_mode(mode);
    }
    if let Some(name) = &case.method {
        let method = MethodId::from_str_name(name).ok_or_else(|| {
            OracleError::InvalidCorpus(format!("case {}: unknown method {name}", case.id))
        })?;
        opts = opts.with_method(method);
    }
    Ok(opts)
}

fn solve_case(case: &CorpusCase) -> Result<Value, OracleError> {
    let node = parse_protocol(&case.input).map_err(|error| OracleError::CaseParse {
        case: case.id.clone(),
        message: error.to_string(),
    })?;
    let problem = to_expr_for_solve(&node).map_err(|error| OracleError::CaseParse {
        case: case.id.clone(),
        message: error.to_string(),
    })?;
    let (solution, report) =
        solve_with_report(&problem, &options(case)?).map_err(|error| OracleError::CaseSolve {
            case: case.id.clone(),
            message: format!("{error:?}"),
        })?;
    if !report.passed()
        || report.overall_confidence() != Some(solution.confidence)
        || (solution.confidence != Confidence::Proved && solution.confidence != Confidence::Numeric)
    {
        return Err(OracleError::Verification {
            case: case.id.clone(),
        });
    }
    // Preserve nested iterated double integrals so SymPy integrates both levels independently.
    let wire_problem = match &problem {
        Expr::Integral { body, .. } if matches!(body.as_ref(), Expr::Integral { .. }) => &problem,
        _ => &solution.problem,
    };
    let mut payload = json!({
        "id": case.id,
        "problem": encode::wire(wire_problem)?,
        "answer": encode::wire_answer(&solution.answer)?,
        "area_mode": case.area_mode,
        "base_set": crate::encode::base_name(solution.domain.base_set),
        "method": solution.method.as_str(),
        "m4": is_m4_method(solution.method),
    });
    // A relation solves for one variable; a system solves for a sorted set.
    match &solution.problem {
        Expr::Rel(..) => payload["var"] = json!(relation_var(case, &solution.problem)),
        Expr::System(_) => payload["vars"] = json!(system_targets(case, &solution.problem)),
        _ => {}
    }
    Ok(payload)
}

pub(crate) fn is_m4_method(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::ComplexArith
            | MethodId::ComplexPolar
            | MethodId::ComplexPolyRoots
            | MethodId::CombinatoricsEval
            | MethodId::BinomialExpansion
            | MethodId::MatrixArith
            | MethodId::MatrixDet
            | MethodId::MatrixInverse
            | MethodId::MatrixRank
            | MethodId::MatrixEigen
            | MethodId::MatrixLu
            | MethodId::MatrixQr
            | MethodId::MatrixSubspace
            | MethodId::VectorOps
            | MethodId::SumFinite
            | MethodId::SeriesConvergence
            | MethodId::SeriesRadius
            | MethodId::ConicClassify
            | MethodId::FunctionAnalyze
            | MethodId::OdeFirstOrder
            | MethodId::OdeSecondOrder
            | MethodId::OdeSystem
            | MethodId::LaplaceTransform
            | MethodId::InverseLaplace
    )
}

fn relation_var(case: &CorpusCase, problem: &Expr) -> String {
    case.target_var
        .clone()
        .unwrap_or_else(|| first_symbol(problem))
}

fn system_targets(case: &CorpusCase, problem: &Expr) -> Vec<String> {
    match &case.system_vars {
        Some(names) => {
            let mut names = names.clone();
            names.sort();
            names
        }
        None => problem
            .free_symbols()
            .iter()
            .map(|symbol| symbol.as_str().to_owned())
            .collect(),
    }
}

fn first_symbol(problem: &Expr) -> String {
    problem
        .free_symbols()
        .iter()
        .next()
        .map_or_else(|| "x".to_owned(), |symbol| symbol.as_str().to_owned())
}

pub(crate) fn summarize_response(response: &Value) -> Result<OracleSummary, OracleError> {
    let cases = response
        .get("cases")
        .and_then(Value::as_array)
        .ok_or_else(|| OracleError::Decode("missing cases array".to_owned()))?;
    let sympy_version = response
        .get("sympy_version")
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_owned();
    let mut disagreements = Vec::new();
    for case in cases {
        let id = case
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or("<missing-id>")
            .to_owned();
        let agree = case.get("agree").and_then(Value::as_bool).unwrap_or(false);
        if !agree {
            disagreements.push(CaseDisagreement {
                id,
                detail: case
                    .get("detail")
                    .and_then(Value::as_str)
                    .unwrap_or("no detail")
                    .to_owned(),
            });
        }
    }
    Ok(OracleSummary {
        total: cases.len(),
        agreed: cases.len() - disagreements.len(),
        disagreements,
        sympy_version,
    })
}
