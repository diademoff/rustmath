//! Batch runner bridging `math-core` and `gap_oracle.py` for differential SymPy gap discovery.

use std::collections::BTreeMap;

use math_core::ast::{Confidence, Expr, MethodId, Opts, SymbolId, Unsupported};
use math_core::{parse_protocol, solve_with_report, to_expr_for_solve};
use serde_json::{Value, json};

use crate::compare::is_m4_method;
use crate::gap_gen::GeneratedGapCase;
pub use crate::gap_report::{
    GapCaseOutcome, GapReport, GapVerdict, TopicGapStats, aggregate_topics, render_markdown,
};
use crate::{OracleError, encode, sympy_bridge};

/// Runs cases through `math-core` and SymPy in bounded chunks to keep Python memory flat.
///
/// # Errors
///
/// Returns [`OracleError`] if any chunk fails bridge execution or JSON decoding.
pub fn run_gap_batch_chunked(
    cases: &[GeneratedGapCase],
    timeout_sec: u64,
    chunk_size: usize,
) -> Result<GapReport, OracleError> {
    if chunk_size == 0 || cases.len() <= chunk_size {
        return run_gap_batch(cases, timeout_sec);
    }
    let mut sympy_version = "unused".to_owned();
    let mut all_outcomes = Vec::with_capacity(cases.len());
    for chunk in cases.chunks(chunk_size) {
        let part = run_gap_batch(chunk, timeout_sec)?;
        if part.sympy_version != "unused" {
            sympy_version = part.sympy_version;
        }
        all_outcomes.extend(part.cases);
    }
    let topics = aggregate_topics(&all_outcomes);
    Ok(GapReport {
        sympy_version,
        topics,
        cases: all_outcomes,
    })
}

/// Runs all generated cases through `math-core` and batches them to `gap_oracle.py`.
///
/// # Errors
///
/// Returns [`OracleError`] when the Python bridge fails or returns malformed JSON.
pub fn run_gap_batch(
    cases: &[GeneratedGapCase],
    timeout_sec: u64,
) -> Result<GapReport, OracleError> {
    let (payloads, mut pre_outcomes) = collect_batch(cases);
    let response = if payloads.is_empty() {
        json!({ "sympy_version": "unused", "cases": [] })
    } else {
        sympy_bridge::run_script(
            "gap_oracle.py",
            &json!({ "timeout_sec": timeout_sec, "cases": payloads }),
        )?
    };
    let sympy_version = response
        .get("sympy_version")
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_owned();
    let results = response
        .get("cases")
        .and_then(Value::as_array)
        .ok_or_else(|| OracleError::Decode("missing gap_oracle cases array".to_owned()))?;
    merge_sympy_results(results, &mut pre_outcomes);
    let outcomes: Vec<GapCaseOutcome> = cases
        .iter()
        .filter_map(|c| pre_outcomes.remove(&c.id))
        .collect();
    let topics = aggregate_topics(&outcomes);
    Ok(GapReport {
        sympy_version,
        topics,
        cases: outcomes,
    })
}

fn collect_batch(cases: &[GeneratedGapCase]) -> (Vec<Value>, BTreeMap<String, GapCaseOutcome>) {
    let mut payloads = Vec::with_capacity(cases.len());
    let mut pre_outcomes = BTreeMap::new();
    for case in cases {
        let (verdict, rust_detail) = match prepare_payload(case) {
            PreparedCase::Send {
                payload,
                rust_detail,
            } => {
                payloads.push(payload);
                (GapVerdict::BothUnsolved, rust_detail)
            }
            PreparedCase::ParseFail(err) => (GapVerdict::ParseFail, err),
        };
        pre_outcomes.insert(case.id.clone(), base_outcome(case, verdict, rust_detail));
    }
    (payloads, pre_outcomes)
}

fn base_outcome(
    case: &GeneratedGapCase,
    verdict: GapVerdict,
    rust_detail: String,
) -> GapCaseOutcome {
    GapCaseOutcome {
        id: case.id.clone(),
        tier: case.tier,
        topic: case.topic.as_ref().to_owned(),
        subtopic: case.subtopic.as_ref().to_owned(),
        pattern: case.pattern.as_ref().to_owned(),
        input: case.input.clone(),
        verdict,
        rust_detail,
        sympy_detail: String::new(),
    }
}

fn merge_sympy_results(results: &[Value], pre_outcomes: &mut BTreeMap<String, GapCaseOutcome>) {
    for item in results {
        let Some(id) = item.get("id").and_then(Value::as_str) else {
            continue;
        };
        if let Some(entry) = pre_outcomes.get_mut(id) {
            entry.verdict = parse_verdict(item.get("verdict").and_then(Value::as_str));
            entry.sympy_detail = item
                .get("detail")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned();
        }
    }
}

enum PreparedCase {
    Send { payload: Value, rust_detail: String },
    ParseFail(String),
}

fn prepare_payload(case: &GeneratedGapCase) -> PreparedCase {
    let node = match parse_protocol(&case.input) {
        Ok(node) => node,
        Err(err) => return PreparedCase::ParseFail(format!("parse: {err}")),
    };
    let problem = match to_expr_for_solve(&node) {
        Ok(expr) => expr,
        Err(err) => return PreparedCase::ParseFail(format!("convert: {err}")),
    };
    let wire_problem = match encode::wire(&problem) {
        Ok(val) => val,
        Err(err) => return PreparedCase::ParseFail(format!("encode: {err}")),
    };
    match solve_with_report(&problem, &build_opts(case)) {
        Ok((solution, report)) => encode_solved(case, &problem, wire_problem, &solution, &report),
        Err(err) => {
            let status = if matches!(err, Unsupported::VerificationFailed { .. }) {
                "verify_failed"
            } else {
                "unsupported"
            };
            PreparedCase::Send {
                payload: unsolved_payload(case, &problem, wire_problem, status),
                rust_detail: format!("{err:?}"),
            }
        }
    }
}

fn encode_solved(
    case: &GeneratedGapCase,
    problem: &Expr,
    wire_problem: Value,
    solution: &math_core::ast::Solution,
    report: &math_core::Report,
) -> PreparedCase {
    let verified = report.passed()
        && report.overall_confidence() == Some(solution.confidence)
        && matches!(
            solution.confidence,
            Confidence::Proved | Confidence::Numeric
        );
    if !verified {
        return PreparedCase::Send {
            payload: unsolved_payload(case, problem, wire_problem, "verify_failed"),
            rust_detail: format!(
                "report_failed(confidence={:?})",
                report.overall_confidence()
            ),
        };
    }
    let wire_sol_problem = encode::wire(&solution.problem).unwrap_or(wire_problem);
    let wire_answer = match encode::wire_answer(&solution.answer) {
        Ok(val) => val,
        Err(err) => {
            return PreparedCase::Send {
                payload: unsolved_payload(case, problem, wire_sol_problem, "verify_failed"),
                rust_detail: format!("answer_encode: {err}"),
            };
        }
    };
    let mut payload = json!({
        "id": case.id,
        "rust_status": "solved",
        "problem": wire_sol_problem,
        "answer": wire_answer,
        "area_mode": case.area_mode,
        "allow_complex": case.allow_complex,
        "base_set": encode::base_name(solution.domain.base_set),
        "method": solution.method.as_str(),
        "m4": is_m4_method(solution.method),
    });
    attach_vars(&mut payload, case, &solution.problem);
    PreparedCase::Send {
        payload,
        rust_detail: format!("solved({})", solution.method.as_str()),
    }
}

fn unsolved_payload(
    case: &GeneratedGapCase,
    problem: &Expr,
    wire_problem: Value,
    status: &str,
) -> Value {
    let mut payload = json!({
        "id": case.id,
        "rust_status": status,
        "problem": wire_problem,
        "allow_complex": case.allow_complex,
        "area_mode": case.area_mode,
        "method": case.method,
    });
    attach_vars(&mut payload, case, problem);
    payload
}

fn attach_vars(payload: &mut Value, case: &GeneratedGapCase, problem: &Expr) {
    match problem {
        Expr::Rel(..) => {
            let var = case.target_var.clone().unwrap_or_else(|| {
                problem
                    .free_symbols()
                    .iter()
                    .next()
                    .map_or_else(|| "x".to_owned(), |s| s.as_str().to_owned())
            });
            payload["var"] = json!(var);
        }
        Expr::System(_) => {
            let vars = case.system_vars.clone().unwrap_or_else(|| {
                problem
                    .free_symbols()
                    .iter()
                    .map(|s| s.as_str().to_owned())
                    .collect()
            });
            payload["vars"] = json!(vars);
        }
        _ => {}
    }
}

fn build_opts(case: &GeneratedGapCase) -> Opts {
    let mut opts = Opts::new();
    if let Some(var) = &case.target_var {
        opts = opts.with_target_var(SymbolId::new(var));
    }
    if let Some(vars) = &case.system_vars {
        opts = opts.with_system_vars(vars.iter().map(SymbolId::new).collect());
    }
    if case.allow_complex {
        opts = opts.with_allow_complex(true);
    }
    if case.area_mode {
        opts = opts.with_area_mode(true);
    }
    if let Some(name) = &case.method
        && let Some(method) = MethodId::from_str_name(name)
    {
        opts = opts.with_method(method);
    }
    opts
}

fn parse_verdict(raw: Option<&str>) -> GapVerdict {
    match raw {
        Some("agreed") => GapVerdict::Agreed,
        Some("disagree") => GapVerdict::Disagree,
        Some("verify_fail") => GapVerdict::VerifyFail,
        Some("solver_gap") => GapVerdict::SolverGap,
        Some("sympy_timeout") => GapVerdict::SympyTimeout,
        _ => GapVerdict::BothUnsolved,
    }
}
