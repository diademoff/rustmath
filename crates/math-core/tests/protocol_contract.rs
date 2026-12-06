#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{Answer, DivergenceKind, Opts, parse_protocol, solve, to_expr};
use serde::Deserialize;

#[derive(Deserialize)]
struct ContractCase {
    id: String,
    proto: String,
    expected_kind: String,
    expected_answer: Option<String>,
    expected_answer_contains: Option<String>,
}

fn load_contract() -> Vec<ContractCase> {
    let raw = include_str!("fixtures/protocol_contract.json");
    serde_json::from_str(raw).expect("valid protocol_contract.json")
}

fn format_answer(answer: &Answer) -> String {
    match answer {
        Answer::Expr(expr) => expr.to_string(),
        Answer::RootSet { roots, .. } => roots
            .iter()
            .map(|r| r.expr.to_string())
            .collect::<Vec<_>>()
            .join(", "),
        Answer::SystemSolution { assignments, .. } => assignments
            .iter()
            .map(|(sym, expr)| format!("{sym} = {expr}"))
            .collect::<Vec<_>>()
            .join(", "),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => match kind {
            DivergenceKind::PosInfinity => "+∞".to_owned(),
            DivergenceKind::NegInfinity => "-∞".to_owned(),
            DivergenceKind::DoesNotExist => "Does not exist".to_owned(),
            _ => "Diverges".to_owned(),
        },
        Answer::Series(series) => series
            .sum
            .as_ref()
            .map_or_else(|| format!("{:?}", series.verdict), ToString::to_string),
        Answer::Ode(ode) => ode.relation.to_string(),
        other => format!("{other:?}"),
    }
}

fn check_case(case: &ContractCase, errors: &mut Vec<String>) {
    let core = match parse_protocol(&case.proto) {
        Ok(core) => core,
        Err(err) => {
            errors.push(format!(
                "[{}] parse failed for {}: {err:?}",
                case.id, case.proto
            ));
            return;
        }
    };
    if core.kind.as_str() != case.expected_kind {
        errors.push(format!(
            "[{}] kind mismatch for {}: got {}, expected {}",
            case.id,
            case.proto,
            core.kind.as_str(),
            case.expected_kind
        ));
        return;
    }
    let expr = match to_expr(&core) {
        Ok(expr) => expr,
        Err(err) => {
            errors.push(format!(
                "[{}] to_expr failed for {}: {err:?}",
                case.id, case.proto
            ));
            return;
        }
    };
    if expr.contains_opaque() {
        errors.push(format!(
            "[{}] Opaque expr for {}: {expr:?}",
            case.id, case.proto
        ));
        return;
    }
    check_expected_answer(case, &expr, errors);
}

fn check_expected_answer(case: &ContractCase, expr: &math_core::Expr, errors: &mut Vec<String>) {
    if case.expected_answer.is_none() && case.expected_answer_contains.is_none() {
        return;
    }
    let solved = match solve(expr, &Opts::default()) {
        Ok(solved) => solved,
        Err(err) => {
            errors.push(format!(
                "[{}] solve failed for {}: {err:?}",
                case.id, case.proto
            ));
            return;
        }
    };
    let actual = format_answer(&solved.answer);
    if let Some(expected) = &case.expected_answer
        && actual != *expected
    {
        errors.push(format!(
            "[{}] answer mismatch for {}: got {actual:?}, expected {expected:?}",
            case.id, case.proto
        ));
    }
    if let Some(needle) = &case.expected_answer_contains
        && !actual.contains(needle.as_str())
    {
        errors.push(format!(
            "[{}] answer missing {needle:?} for {}: got {actual:?}",
            case.id, case.proto
        ));
    }
}

#[test]
fn all_protocol_contract_cases_parse_convert_and_match_answers() {
    let cases = load_contract();
    assert!(cases.len() >= 50, "expected >= 50 contract cases");

    let mut errors = Vec::new();
    for case in &cases {
        check_case(case, &mut errors);
    }

    assert!(
        errors.is_empty(),
        "protocol contract failures ({}):\n{}",
        errors.len(),
        errors.join("\n")
    );
}
