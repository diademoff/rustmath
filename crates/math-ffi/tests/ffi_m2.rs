#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! Host integration tests for M2 DTO rendering.

use math_ffi::{LocaleDto, SolveRequest, SolveResponse, ffi_solve, ffi_solve_json};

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

fn assert_ok(response: &SolveResponse) {
    assert!(response.ok, "expected ok, got: {:?}", response.error);
    assert!(response.verify.passed);
    assert_eq!(response.verify.overall_confidence, "proved");
}

#[test]
fn polynomial_en_renders_verified_answer() {
    let response = solve("{x^3-1=0}", LocaleDto::En);
    assert_ok(&response);
    assert_eq!(response.method_id, "higher_poly_rational_roots");
    assert_eq!(response.answer, "1");
    assert!(!response.method_label.is_empty());
}

#[test]
fn polynomial_ru_renders_verified_answer() {
    let response = solve("{x^3-1=0}", LocaleDto::Ru);
    assert_ok(&response);
    assert_eq!(response.method_id, "higher_poly_rational_roots");
    assert_eq!(response.answer, "1");
    assert!(response.steps.iter().all(|step| !step.text.contains("ARG")));
}

#[test]
fn radical_equation_renders_in_both_locales() {
    for locale in [LocaleDto::En, LocaleDto::Ru] {
        let response = solve("{root({4},{x})=2}", locale);
        assert_ok(&response);
        assert_eq!(response.method_id, "radical_eq_isolate_square");
        assert_eq!(response.answer, "16");
    }
}

#[test]
fn inequality_renders_interval_set_in_both_locales() {
    for locale in [LocaleDto::En, LocaleDto::Ru] {
        let response = solve("{x^2-5x+6<0}", locale);
        assert_ok(&response);
        assert_eq!(response.method_id, "inequality_sign_chart");
        assert_eq!(response.answer, "x ∈ (2, 3)");
    }
}

#[test]
fn parametric_inequality_counts_branch_steps() {
    let mut input = request("{x^2>a}", LocaleDto::En);
    input.target_var = Some("x".to_owned());
    let response = ffi_solve(&input);
    assert_ok(&response);
    assert_eq!(response.method_id, "inequality_parametric");
    assert!(response.answer.contains("a < 0"), "{}", response.answer);
    assert!(response.answer.contains("a > 0"), "{}", response.answer);
    assert!(response.verify.step_count as usize > response.steps.len());
}

#[test]
fn parametric_inequality_ru_is_localized() {
    let mut input = request("{x^2>a}", LocaleDto::Ru);
    input.target_var = Some("x".to_owned());
    let response = ffi_solve(&input);
    assert_ok(&response);
    assert!(response.answer.starts_with("если "), "{}", response.answer);
    assert!(response.answer.contains("(-inf, +inf)"));
}

#[test]
fn system_3x3_has_four_verified_alternatives_en() {
    let response = solve(
        "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}",
        LocaleDto::En,
    );
    assert_ok(&response);
    assert_eq!(response.method_id, "system_gaussian");
    assert_eq!(response.answer, "x = 2, y = 2, z = 2");
    assert_eq!(response.alternatives.len(), 4);
    assert!(
        response
            .alternatives
            .iter()
            .all(|alt| !alt.steps.is_empty())
    );
}

#[test]
fn system_3x3_has_four_verified_alternatives_ru() {
    let response = solve(
        "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}",
        LocaleDto::Ru,
    );
    assert_ok(&response);
    assert_eq!(response.answer, "x = 2, y = 2, z = 2");
    assert_eq!(response.alternatives.len(), 4);
    assert!(
        response
            .alternatives
            .iter()
            .all(|alt| !alt.method_label.is_empty())
    );
}

#[test]
fn ffi_solve_json_forwards_system_vars() {
    let payload = serde_json::json!({
        "protocol_input": "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}",
        "system_vars": ["x", "y"],
        "locale": "en",
    });
    let response: SolveResponse =
        serde_json::from_str(&ffi_solve_json(&payload.to_string())).unwrap();
    assert_ok(&response);
    assert_eq!(response.method_id, "system_parametric");
    assert!(response.answer.contains("-1+a = 0"), "{}", response.answer);
    assert!(response.answer.contains("(free: y)"), "{}", response.answer);
}

#[test]
fn ffi_solve_json_keeps_m1_requests_backward_compatible() {
    let payload = serde_json::json!({
        "protocol_input": "{x^2-5x+6=0}",
        "locale": "en",
    });
    let response: SolveResponse =
        serde_json::from_str(&ffi_solve_json(&payload.to_string())).unwrap();
    assert_ok(&response);
    assert_eq!(response.answer, "2, 3");
    assert_eq!(response.alternatives.len(), 1);
}

#[test]
fn ffi_solve_json_polynomial_ru_round_trips() {
    let payload = serde_json::json!({
        "protocol_input": "{x^3-1=0}",
        "locale": "ru",
    });
    let response: SolveResponse =
        serde_json::from_str(&ffi_solve_json(&payload.to_string())).unwrap();
    assert_ok(&response);
    assert_eq!(response.answer, "1");
    assert!(!response.method_label.is_empty());
}
