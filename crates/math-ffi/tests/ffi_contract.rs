#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! Host integration tests for the flat `math-ffi` DTO contract.

use math_ffi::{ErrorCodeDto, LocaleDto, SolveErrorDto, SolveRequest, SolveResponse};
use math_ffi::{ffi_parse, ffi_solve, ffi_solve_json};

const ARITHMETIC: &str = "{frac({2},{3})+frac({5},{6})}";
const LINEAR: &str = "{2x+3=7}";
const QUADRATIC_FACTORABLE: &str = "{x^2-5x+6=0}";
const QUADRATIC_IRRATIONAL: &str = "{x^2-2x-1=0}";
const QUADRATIC_NO_REAL: &str = "{x^2+1=0}";
const OUT_OF_SCOPE: &str = "{sigma_def({i},{1},{5},{i})}";
const MULTI_VARIABLE: &str = "{x+y=1}";

fn request(protocol: &str, locale: LocaleDto) -> SolveRequest {
    SolveRequest {
        protocol_input: protocol.to_owned(),
        target_var: None,
        system_vars: None,
        method: None,
        locale,
    }
}

fn solve(protocol: &str, locale: LocaleDto) -> SolveResponse {
    ffi_solve(&request(protocol, locale))
}

fn assert_ok(response: &SolveResponse) -> &SolveResponse {
    assert!(response.ok, "expected ok, got: {:?}", response.error);
    assert!(response.error.is_none());
    response
}

fn assert_error(response: &SolveResponse) -> &SolveErrorDto {
    assert!(!response.ok);
    assert!(response.verify.step_count == 0);
    response.error.as_ref().expect("error payload")
}

#[test]
fn arithmetic_en_solves_and_verifies() {
    let response = solve(ARITHMETIC, LocaleDto::En);
    let response = assert_ok(&response);
    assert_eq!(response.answer, "3/2");
    assert!(response.verify.passed);
    assert!(!response.steps.is_empty());
}

#[test]
fn arithmetic_ru_solves_and_verifies() {
    let response = solve(ARITHMETIC, LocaleDto::Ru);
    let response = assert_ok(&response);
    assert_eq!(response.answer, "3/2");
    assert!(response.verify.passed);
    assert!(!response.steps.is_empty());
}

#[test]
fn linear_en_solves_to_single_root() {
    let response = solve(LINEAR, LocaleDto::En);
    let response = assert_ok(&response);
    assert_eq!(response.method_id, "linear_standard");
    assert_eq!(response.answer, "2");
    assert!(response.verify.passed);
}

#[test]
fn linear_ru_solves_to_single_root() {
    let response = solve(LINEAR, LocaleDto::Ru);
    let response = assert_ok(&response);
    assert_eq!(response.method_id, "linear_standard");
    assert_eq!(response.answer, "2");
    assert!(response.verify.passed);
}

#[test]
fn factorable_quadratic_en_has_one_alternative() {
    let response = solve(QUADRATIC_FACTORABLE, LocaleDto::En);
    let response = assert_ok(&response);
    assert_eq!(response.alternatives.len(), 1);
    assert!(response.verify.passed);
    assert_eq!(response.method_id, "quadratic_factoring");
}

#[test]
fn factorable_quadratic_ru_has_one_alternative() {
    let response = solve(QUADRATIC_FACTORABLE, LocaleDto::Ru);
    let response = assert_ok(&response);
    assert_eq!(response.alternatives.len(), 1);
    assert!(response.verify.passed);
    assert_eq!(response.method_id, "quadratic_factoring");
}

#[test]
fn irrational_quadratic_en_is_proved() {
    let response = solve(QUADRATIC_IRRATIONAL, LocaleDto::En);
    let response = assert_ok(&response);
    assert!(response.verify.passed);
    assert_eq!(response.verify.overall_confidence, "proved");
    assert!(response.answer.contains("sqrt"));
}

#[test]
fn irrational_quadratic_ru_is_proved() {
    let response = solve(QUADRATIC_IRRATIONAL, LocaleDto::Ru);
    let response = assert_ok(&response);
    assert!(response.verify.passed);
    assert!(response.answer.contains("sqrt"));
}

#[test]
fn no_real_roots_en_is_verified_no_solution() {
    let response = solve(QUADRATIC_NO_REAL, LocaleDto::En);
    let response = assert_ok(&response);
    assert!(response.verify.passed);
    assert_eq!(response.answer, "No real solution");
}

#[test]
fn no_real_roots_ru_is_localized() {
    let response = solve(QUADRATIC_NO_REAL, LocaleDto::Ru);
    let response = assert_ok(&response);
    assert!(response.verify.passed);
    assert_eq!(response.answer, "Действительных корней нет");
}

#[test]
fn out_of_scope_en_maps_code_and_message() {
    let response = solve(OUT_OF_SCOPE, LocaleDto::En);
    let error = assert_error(&response);
    assert_eq!(error.code, ErrorCodeDto::OutOfScope);
    assert_eq!(error.message, "This problem is outside the supported scope");
}

#[test]
fn out_of_scope_ru_maps_localized_message() {
    let response = solve(OUT_OF_SCOPE, LocaleDto::Ru);
    let error = assert_error(&response);
    assert_eq!(error.code, ErrorCodeDto::OutOfScope);
    assert_eq!(error.message, "Эта задача выходит за рамки поддерживаемых");
}

#[test]
fn parse_error_en_is_mapped() {
    let response = solve("{2x+", LocaleDto::En);
    let error = assert_error(&response);
    assert_eq!(error.code, ErrorCodeDto::ParseError);
    assert!(error.message.starts_with("Parse error:"));
}

#[test]
fn parse_error_ru_is_localized() {
    let response = solve("{2x+", LocaleDto::Ru);
    let error = assert_error(&response);
    assert_eq!(error.code, ErrorCodeDto::ParseError);
    assert!(error.message.starts_with("Ошибка разбора:"));
}

#[test]
fn multi_variable_needs_assumption() {
    let response = solve(MULTI_VARIABLE, LocaleDto::En);
    let error = assert_error(&response);
    assert_eq!(error.code, ErrorCodeDto::NeedsAssumption);
    assert!(error.detail.contains('x'));
    assert!(error.detail.contains('y'));
}

#[test]
fn target_var_forwarding_accepts_named_variable() {
    let mut input = request("{2x+3=7}", LocaleDto::En);
    input.target_var = Some("x".to_owned());
    let response = ffi_solve(&input);
    assert!(response.ok);
    assert_eq!(response.method_id, "linear_standard");
}

#[test]
fn target_var_forwarding_rejects_foreign_variable() {
    let mut input = request(LINEAR, LocaleDto::En);
    input.target_var = Some("y".to_owned());
    let response = ffi_solve(&input);
    assert_eq!(assert_error(&response).code, ErrorCodeDto::OutOfScope);
}

#[test]
fn method_forwarding_selects_formula() {
    let mut input = request(QUADRATIC_FACTORABLE, LocaleDto::En);
    input.method = Some("quadratic_formula".to_owned());
    let response = ffi_solve(&input);
    assert_ok(&response);
    assert_eq!(response.method_id, "quadratic_formula");
    assert!(response.alternatives.is_empty());
}

#[test]
fn method_forwarding_selects_factoring() {
    let mut input = request(QUADRATIC_FACTORABLE, LocaleDto::En);
    input.method = Some("quadratic_factoring".to_owned());
    let response = ffi_solve(&input);
    assert_ok(&response);
    assert_eq!(response.method_id, "quadratic_factoring");
}

#[test]
fn unknown_method_is_a_parse_error() {
    let mut input = request(LINEAR, LocaleDto::En);
    input.method = Some("magic".to_owned());
    let response = ffi_solve(&input);
    let error = assert_error(&response);
    assert_eq!(error.code, ErrorCodeDto::ParseError);
    assert!(error.detail.contains("magic"));
}

#[test]
fn ffi_parse_reports_kind_and_no_opaque() {
    let response = ffi_parse(LINEAR);
    assert!(response.ok);
    assert_eq!(response.node_kind.as_deref(), Some("EQUALS"));
    assert!(response.canonical_display.is_some());
    assert!(!response.contains_opaque);
}

#[test]
fn ffi_parse_flags_opaque_subtrees() {
    let response = ffi_parse(OUT_OF_SCOPE);
    assert!(response.ok);
    assert!(response.contains_opaque);
}

#[test]
fn ffi_parse_maps_malformed_input() {
    let response = ffi_parse("{2x+");
    assert!(!response.ok);
    assert!(response.canonical_display.is_none());
    assert!(response.node_kind.is_none());
    let error = response.error.expect("parse error");
    assert_eq!(error.code, ErrorCodeDto::ParseError);
}

#[test]
fn ffi_solve_json_round_trips_en() {
    let json = serde_json::to_string(&request(LINEAR, LocaleDto::En)).unwrap();
    let response: SolveResponse = serde_json::from_str(&ffi_solve_json(&json)).unwrap();
    assert!(response.ok);
    assert_eq!(response.answer, "2");
}

#[test]
fn ffi_solve_json_round_trips_ru() {
    let json = serde_json::to_string(&request(QUADRATIC_NO_REAL, LocaleDto::Ru)).unwrap();
    let response: SolveResponse = serde_json::from_str(&ffi_solve_json(&json)).unwrap();
    assert!(response.ok);
    assert_eq!(response.answer, "Действительных корней нет");
}

#[test]
fn ffi_solve_json_accepts_minimal_payload() {
    let response: SolveResponse =
        serde_json::from_str(&ffi_solve_json("{\"protocol_input\":\"{2x+3=7}\"}")).unwrap();
    assert!(response.ok);
    assert_eq!(response.answer, "2");
}

#[test]
fn ffi_solve_json_malformed_json_never_panics() {
    let payload = ffi_solve_json("not json at all");
    let response: SolveResponse = serde_json::from_str(&payload).unwrap();
    assert!(!response.ok);
    assert_eq!(
        response.error.expect("error").code,
        ErrorCodeDto::ParseError
    );
}

#[test]
fn empty_input_is_a_parse_error() {
    let response = solve("", LocaleDto::En);
    assert_eq!(assert_error(&response).code, ErrorCodeDto::ParseError);
}

#[test]
fn localized_step_text_differs_between_locales() {
    let english = solve(ARITHMETIC, LocaleDto::En);
    let russian = solve(ARITHMETIC, LocaleDto::Ru);
    assert_ne!(
        english.steps.first().map(|step| &step.text),
        russian.steps.first().map(|step| &step.text)
    );
}

#[test]
fn step_cards_carry_verified_confidence() {
    let response = solve(LINEAR, LocaleDto::En);
    let response = assert_ok(&response);
    assert!(response.steps.iter().all(|step| step.verified));
    assert!(
        response
            .steps
            .iter()
            .all(|step| step.confidence == "proved")
    );
    assert!(response.steps.iter().all(|step| !step.text.is_empty()));
}

#[test]
fn alternative_cards_are_fully_rendered() {
    let response = solve(QUADRATIC_FACTORABLE, LocaleDto::Ru);
    let response = assert_ok(&response);
    let alternative = response.alternatives.first().expect("alternative");
    assert_eq!(alternative.method_id, "quadratic_formula");
    assert!(!alternative.method_label.is_empty());
    assert!(!alternative.answer.is_empty());
    assert!(!alternative.steps.is_empty());
}
