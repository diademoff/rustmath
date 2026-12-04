//! Corpus decoding, wire encoding and report comparison.

use math_core::ast::{Answer, Expr, FuncKind, MathConst, Opts};
use math_core::{parse_protocol, solve, to_expr, verify};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{CaseDisagreement, OracleError, OracleSummary};

/// One curated corpus entry.
#[derive(Clone, Debug, Deserialize)]
pub struct CorpusCase {
    /// Stable case identifier.
    pub id: String,
    /// Topic tag used for reporting.
    pub topic: String,
    /// Keyboard-protocol input.
    pub input: String,
}

/// Curated M1 corpus file.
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

fn solve_case(case: &CorpusCase) -> Result<Value, OracleError> {
    let node = parse_protocol(&case.input).map_err(|error| OracleError::CaseParse {
        case: case.id.clone(),
        message: error.to_string(),
    })?;
    let problem = to_expr(&node).map_err(|error| OracleError::CaseParse {
        case: case.id.clone(),
        message: error.to_string(),
    })?;
    let solution = solve(&problem, &Opts::new()).map_err(|error| OracleError::CaseSolve {
        case: case.id.clone(),
        message: format!("{error:?}"),
    })?;
    if !verify(&solution).passed() {
        return Err(OracleError::Verification {
            case: case.id.clone(),
        });
    }
    let mut payload = json!({
        "id": case.id,
        "problem": wire(&solution.problem)?,
        "answer": wire_answer(&solution.answer)?,
    });
    if matches!(solution.problem, Expr::Rel(..)) {
        payload["var"] = json!(target_variable(&solution.problem));
    }
    Ok(payload)
}

fn target_variable(problem: &Expr) -> String {
    problem
        .free_symbols()
        .iter()
        .next()
        .map_or_else(|| "x".to_owned(), |symbol| symbol.as_str().to_owned())
}

fn wire(expr: &Expr) -> Result<Value, OracleError> {
    Ok(match expr {
        Expr::Int(value) => json!({ "int": value.to_string() }),
        Expr::Rat(value) => json!({
            "rat": { "num": value.numer().to_string(), "den": value.denom().to_string() }
        }),
        Expr::Const(kind) => json!({ "const": const_name(*kind) }),
        Expr::Symbol(name) => json!({ "symbol": name.as_str() }),
        Expr::Pow(base, exponent) => {
            json!({ "pow": { "base": wire(base)?, "exp": wire(exponent)? } })
        }
        Expr::Mul(items) => json!({ "mul": wire_all(items)? }),
        Expr::Add(items) => json!({ "add": wire_all(items)? }),
        Expr::Func(kind, args) => json!({
            "func": { "kind": func_name(*kind), "args": wire_all(args)? }
        }),
        Expr::Rel(op, left, right) => json!({
            "rel": { "op": op.as_str(), "left": wire(left)?, "right": wire(right)? }
        }),
        Expr::Opaque(_) => {
            return Err(OracleError::Encode(
                "opaque node is out of scope".to_owned(),
            ));
        }
        _ => return Err(OracleError::Encode("unknown expression variant".to_owned())),
    })
}

fn wire_all(items: &[Expr]) -> Result<Vec<Value>, OracleError> {
    items.iter().map(wire).collect()
}

fn wire_answer(answer: &Answer) -> Result<Value, OracleError> {
    Ok(match answer {
        Answer::Expr(expr) => json!({ "kind": "expr", "expr": wire(expr)? }),
        Answer::RootSet { roots, .. } => {
            let encoded = roots
                .iter()
                .map(|root| {
                    Ok(json!({
                        "expr": wire(&root.expr)?,
                        "multiplicity": root.multiplicity,
                    }))
                })
                .collect::<Result<Vec<Value>, OracleError>>()?;
            json!({ "kind": "roots", "roots": encoded })
        }
        Answer::NoSolution { .. } => json!({ "kind": "no_solution" }),
        Answer::Identity(_) => json!({ "kind": "identity" }),
        _ => return Err(OracleError::Encode("unknown answer variant".to_owned())),
    })
}

fn const_name(kind: MathConst) -> &'static str {
    match kind {
        MathConst::Pi => "pi",
        MathConst::E => "e",
        MathConst::I => "i",
        _ => "unknown",
    }
}

fn func_name(kind: FuncKind) -> &'static str {
    match kind {
        FuncKind::Sqrt => "sqrt",
        FuncKind::Abs => "abs",
        _ => "unknown",
    }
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
