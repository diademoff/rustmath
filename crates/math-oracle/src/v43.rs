//! In-memory v4.3 differential cases and an independent checker for candidate answers.

use std::collections::BTreeSet;

use math_core::{Answer, Completeness, Endpoint, Expr, parse_protocol, to_expr};
use seedgen::rng::Rng;
use serde_json::{Value, json};

use crate::{OracleError, OracleSummary, compare, encode, sympy_bridge};

const GUARDED: &str =
    "{=({root2({sin({x})})*cos({y})},{0})},{=({2*(sin({x}))^2-cos({2*y})-2},{0})}";
const PHASES: [i64; 5] = [3, 5, 6, 8, 10];
const COS_FREQS: [i64; 4] = [1, 2, 4, 6];

fn bounded_pair(upper: &str, cmp: &str) -> String {
    let bounds = r"{>=({x},{0})},{<({x},{2*\pi})},{>=({y},{0})},{@({y},{#})}"
        .replace('@', cmp)
        .replace('#', upper);
    format!("{{system({GUARDED},{bounds})}}")
}

fn phase(d: i64) -> String {
    r"{(1+2*cos({x}))*root2({sin({x+frac({\pi},{#})})})=0}".replace('#', &d.to_string())
}

fn cosine_ratio(n: i64) -> String {
    "{frac({abs({cos({x})})},{cos({x})})=1-sin({#*x})}".replace('#', &n.to_string())
}

fn radical(n: i64) -> String {
    "{root2({1+cos({#*x})})=sin({#*x})}".replace('#', &n.to_string())
}

fn weighted_pair(n: i64) -> String {
    "{system({=({sin({x})+#*tan({y})},{0})},{=({(sin({x}))^2+(tan({y}))^2},{1})})}"
        .replace('#', &n.to_string())
}

fn fixed_cases() -> Vec<String> {
    let mut cases = vec![
        "{frac({abs({sin({x})})},{sin({x})})=1-cos({2*x})}".to_owned(),
        "{frac({abs({1-cos({x})})},{1-cos({x})})*sin({x})=4*(sin({x}))^2*cos({x})}".to_owned(),
        "{log({3*sin({x})-cos({x})},{2})+log({cos({x})},{2})=0}".to_owned(),
        "{4^(sin({x}))+2^(5-2*sin({x}))=18}".to_owned(),
        "{root2({1-cos({2*x})})=sin({2*x})}".to_owned(),
        "{frac({log({1-frac({3},{2})*x},{3})},{log({2*x},{9})})>=1}".to_owned(),
        "{log({log({x-2},{3})},{0.5})>=1}".to_owned(),
        phase(4),
        format!("{{system({GUARDED})}}"),
        bounded_pair(r"frac({3*\pi},{2})", "<"),
    ];
    for sign in ["+", "-"] {
        cases.push(
            "{system({=({sin({x})@tan({y})},{0})},{=({(sin({x}))^2+(tan({y}))^2},{1})})}"
                .replace('@', sign),
        );
    }
    cases
}

fn acot(k: i64) -> String {
    format!("{{sin({{{k}*acot({{x}})}})=1}}")
}

fn nested_log(n: i64) -> String {
    let a = (n * (n + 1)).to_string();
    "{log({log({root2({@-x})},{x})},{frac({x},{@})})>0}".replace('@', &a)
}

fn power(b: u64) -> String {
    let c = 2 * b + 1;
    format!("{{abs({{x-{b}}})^(2*x^2-{c}*x)>1}}")
}

fn varied_cases() -> [Vec<String>; 5] {
    let boxes = [r"frac({3*\pi},{2})", r"frac({5*\pi},{2})", r"4*\pi"];
    [
        PHASES.map(phase).into(),
        COS_FREQS.map(cosine_ratio).into(),
        (1..=8).map(radical).collect(),
        (2..=8).map(weighted_pair).collect(),
        boxes.map(|upper| bounded_pair(upper, "<=")).into(),
    ]
}

/// Returns the regression inputs plus seeded variants, without consulting the solver.
#[must_use]
pub fn generate(seed: u64) -> Vec<String> {
    let mut rng = Rng::new(seed, 43);
    let mut cases = fixed_cases();
    cases.extend([5, rng.range_i64(2, 4), rng.range_i64(6, 10)].map(acot));
    cases.extend([2, rng.range_i64(3, 12)].map(nested_log));
    cases.extend([3, 4 + seed % 9].map(power));
    for mut group in varied_cases() {
        cases.push(group.swap_remove(rng.range_usize(0, group.len() - 1)));
    }
    cases
}

fn parse(input: &str) -> Result<Expr, OracleError> {
    let raw = parse_protocol(input).map_err(|error| OracleError::CaseParse {
        case: input.to_owned(),
        message: error.to_string(),
    })?;
    to_expr(&raw).map_err(|error| OracleError::CaseParse {
        case: input.to_owned(),
        message: error.to_string(),
    })
}

// Match the original trees: SymPy would cancel e.g. x/x and lose the excluded point.
fn supported_inputs() -> Result<BTreeSet<Expr>, OracleError> {
    let mut inputs = fixed_cases();
    // The negative sign is checkable, but currently rejected by the solver.
    inputs.push(r"{(1-2*cos({x}))*root2({sin({x+frac({\pi},{4})})})=0}".to_owned());
    inputs.extend((2..=10).map(acot));
    inputs.extend(varied_cases().into_iter().flatten());
    inputs.extend((2..=12).map(nested_log));
    inputs.extend((3..=12).map(power));
    inputs.iter().map(|input| parse(input)).collect()
}

// Bound recursive wire encoding as well as the work sent to SymPy.
fn scalar(expr: &Expr, depth: usize, remaining: &mut usize) -> bool {
    if depth > 12 || *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    match expr {
        Expr::Int(n) => n.to_i64().is_some(),
        Expr::Rat(r) => r.numer().to_i64().is_some() && r.denom().to_i64().is_some(),
        Expr::Const(_) => true,
        Expr::Symbol(name) => name.as_str().len() <= 32,
        Expr::Pow(..) | Expr::Add(_) | Expr::Mul(_) | Expr::Func(..) => {
            !expr.any_child(|child| !scalar(child, depth + 1, remaining))
        }
        _ => false,
    }
}

fn candidate(answer: &Answer) -> Result<Value, OracleError> {
    let fits = |expr: &Expr| scalar(expr, 0, &mut 64);
    let valid = match answer {
        Answer::RootSet { roots, .. } => {
            roots.len() <= 64 && roots.iter().all(|root| fits(&root.expr))
        }
        Answer::PeriodicSet { families, .. } => {
            families.len() <= 64
                && families
                    .iter()
                    .all(|f| f.param.as_str().len() <= 32 && fits(&f.base) && fits(&f.period))
        }
        Answer::SolutionTuples { vars, tuples, .. } => {
            vars.len() == 2
                && tuples.len() <= 64
                && tuples
                    .iter()
                    .all(|row| row.len() == 2 && row.values().all(fits))
        }
        Answer::IntervalSet { intervals, .. } => {
            intervals.len() <= 64
                && intervals.iter().all(|i| {
                    [i.lower(), i.upper()].iter().all(|b| match b.endpoint() {
                        Endpoint::Finite(value) => fits(value),
                        Endpoint::NegInf | Endpoint::PosInf => true,
                        _ => false,
                    })
                })
        }
        _ => false,
    };
    if !valid {
        return Ok(json!({"kind": "unsupported or oversized answer"}));
    }
    encode::wire_answer(answer)
}

fn request(input: &str, answer: &Answer, supported: &BTreeSet<Expr>) -> Result<Value, OracleError> {
    let problem = parse(input)?;
    if !supported.contains(&problem) {
        return Err(OracleError::InvalidCorpus(format!(
            "unsupported v4.3 input: {input}"
        )));
    }
    let complete = match answer {
        Answer::RootSet { completeness, .. }
        | Answer::SolutionTuples { completeness, .. }
        | Answer::PeriodicSet { completeness, .. } => *completeness == Completeness::Complete,
        _ => true,
    };
    Ok(json!({
        "id": input,
        "problem": encode::wire(&problem)?,
        "answer": candidate(answer)?,
        "complete": complete,
    }))
}

/// Checks candidates against the original inputs, including deliberately altered answers.
/// Agreement requires the complete solution set and a `Complete` claim where applicable.
///
/// # Errors
///
/// Empty batches, unsupported problems, encoding errors and failed or incomplete
/// Python runs are errors. Mathematical differences appear in the summary.
pub fn check(cases: &[(String, Answer)]) -> Result<OracleSummary, OracleError> {
    if cases.is_empty() {
        return Err(OracleError::EmptyCorpus);
    }
    let supported = supported_inputs()?;
    let batch = cases
        .iter()
        .map(|(input, answer)| request(input, answer, &supported))
        .collect::<Result<Vec<_>, _>>()?;
    let response = sympy_bridge::run_script("oracle_v43.py", &Value::Array(batch))?;
    let summary = compare::summarize_response(&response)?;
    if summary.total != cases.len() || summary.sympy_version != "1.14.0" {
        return Err(OracleError::Decode(format!(
            "invalid v4.3 report: {summary:?}"
        )));
    }
    Ok(summary)
}
