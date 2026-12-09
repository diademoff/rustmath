#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! Contract tests for the server-driven action hints across M1-M4 inputs.

use math_ffi::{ActionHintDto, ErrorCodeDto, LocaleDto, SolveRequest, SolveResponse, ffi_solve};

const FUNCTION_EQ: &str = "{y=x^2-4}";
const CIRCLE: &str = "{x^2+y^2-4=0}";
const ELLIPSE: &str = "{x^2/9+y^2/4-1=0}";
const COMPLEX: &str = "{3+4\\i}";
const NEGATIVE_DISCRIMINANT: &str = "{x^2+2x+5=0}";
const MATRIX: &str = "{mat({mat_row({2},{0})},{mat_row({0},{3})})}";
const BINOMIAL: &str = "{(2x+1)^3}";

fn request(protocol: &str) -> SolveRequest {
    SolveRequest {
        protocol_input: protocol.to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    }
}

fn solve(protocol: &str) -> SolveResponse {
    ffi_solve(&request(protocol))
}

fn action<'a>(response: &'a SolveResponse, id: &str) -> &'a ActionHintDto {
    response
        .available_actions
        .iter()
        .find(|action| action.id == id)
        .unwrap_or_else(|| panic!("missing action {id}"))
}

fn ids(response: &SolveResponse) -> Vec<&str> {
    response
        .available_actions
        .iter()
        .map(|action| action.id.as_str())
        .collect()
}

/// Applies a hint exactly like the UI does: copy the patch into a new request.
fn apply_on(mut request: SolveRequest, hint: &ActionHintDto) -> SolveResponse {
    if hint.patch.clear_method {
        request.method = None;
    }
    if let Some(method) = &hint.patch.method {
        request.method = Some(method.clone());
    }
    request.allow_complex = hint.patch.allow_complex.unwrap_or(request.allow_complex);
    if hint.patch.clear_analysis_mode {
        request.analysis_mode = None;
    }
    if let Some(mode) = &hint.patch.analysis_mode {
        request.analysis_mode = Some(mode.clone());
    }
    request.area_mode = hint.patch.area_mode.unwrap_or(request.area_mode);
    request.deriv_order = hint.patch.deriv_order.or(request.deriv_order);
    if hint.patch.clear_target_var {
        request.target_var = None;
    }
    ffi_solve(&request)
}

fn apply(protocol: &str, hint: &ActionHintDto) -> SolveResponse {
    apply_on(request(protocol), hint)
}

fn assert_ok(response: &SolveResponse) {
    assert!(response.ok, "expected ok, got {:?}", response.error);
}

#[test]
fn multivariable_equation_keeps_actions_on_needs_assumption() {
    let response = solve(FUNCTION_EQ);
    assert_eq!(
        response.error.as_ref().map(|error| error.code),
        Some(ErrorCodeDto::NeedsAssumption)
    );
    assert!(!response.available_actions.is_empty());
    assert_eq!(action(&response, "function").label, "Analyze function");
    assert_eq!(
        action(&response, "function").patch.analysis_mode.as_deref(),
        Some("function")
    );
    assert!(action(&response, "conic").patch.clear_target_var);
}

#[test]
fn analyze_function_applies_cleanly_to_multivariable_equation() {
    let response = solve(FUNCTION_EQ);
    let applied = apply(FUNCTION_EQ, action(&response, "function"));
    assert_ok(&applied);
    assert_eq!(applied.method_id, "function_analyze");
    assert!(!applied.structured_sections.is_empty());
}

#[test]
fn two_variable_quadratics_offer_conic_classification() {
    for protocol in [CIRCLE, ELLIPSE] {
        let response = solve(protocol);
        let hint = action(&response, "conic");
        assert_eq!(hint.label, "Classify conic");
        assert_eq!(hint.patch.analysis_mode.as_deref(), Some("conic"));
        assert_ok(&apply(protocol, hint));
    }
}

#[test]
fn complex_expression_offers_polar_form() {
    let response = solve(COMPLEX);
    assert_ok(&response);
    let hint = action(&response, "polar");
    assert_eq!(hint.label, "Polar form");
    assert_eq!(hint.patch.analysis_mode.as_deref(), Some("polar"));
    // The polar kernel certifies special arguments only, so applying the hint
    // is checked on a quarter-turn value.
    let applied = apply("{1+1\\i}", action(&solve("{1+1\\i}"), "polar"));
    assert_ok(&applied);
    assert_eq!(applied.method_id, "complex_polar");
}

#[test]
fn negative_discriminant_quadratic_offers_solve_over_c() {
    let response = solve(NEGATIVE_DISCRIMINANT);
    assert_ok(&response);
    let hint = action(&response, "allow_complex");
    assert_eq!(hint.label, "Solve over ℂ");
    assert_eq!(hint.patch.allow_complex, Some(true));
    assert_ok(&apply(NEGATIVE_DISCRIMINANT, hint));
}

#[test]
fn square_matrix_offers_all_matrix_actions() {
    let response = solve(MATRIX);
    assert_ok(&response);
    assert_eq!(
        ids(&response),
        vec![
            "matrix_inverse",
            "matrix_rank",
            "matrix_eigen",
            "matrix_det"
        ]
    );
    let expected = [
        ("matrix_inverse", "matrix_inverse", "Inverse"),
        ("matrix_rank", "matrix_rank", "Rank"),
        ("matrix_eigen", "matrix_eigen", "Eigenvalues"),
        ("matrix_det", "matrix_det", "Determinant"),
    ];
    for (id, method, label) in expected {
        let hint = action(&response, id);
        assert_eq!(hint.label, label);
        assert_eq!(hint.patch.method.as_deref(), Some(method));
        let applied = apply(MATRIX, hint);
        assert_ok(&applied);
        assert_eq!(applied.method_id, method);
    }
}

#[test]
fn binomial_power_offers_expansion() {
    let response = solve(BINOMIAL);
    let hint = action(&response, "binomial");
    assert_eq!(hint.label, "Expand binomial");
    assert_eq!(hint.patch.method.as_deref(), Some("binomial_expansion"));
    let applied = apply(BINOMIAL, hint);
    assert_ok(&applied);
    assert_eq!(applied.method_id, "binomial_expansion");
}

#[test]
fn russian_labels_are_localized() {
    let mut request = request(CIRCLE);
    request.locale = LocaleDto::Ru;
    let response = ffi_solve(&request);
    assert_eq!(action(&response, "conic").label, "Классифицировать конику");
}

#[test]
fn editor_protocol_echoes_request_input() {
    let response = solve(BINOMIAL);
    assert_ok(&response);
    assert_eq!(response.editor_protocol, BINOMIAL);
    let failed = solve("not a protocol");
    assert_eq!(failed.editor_protocol, "not a protocol");
}

#[test]
fn active_function_mode_stays_toggleable_even_when_solve_fails() {
    // Non-differentiable `abs(x)` fails function analysis, yet the active chip must remain
    // on the error response so the UI can toggle back to default evaluation.
    let proto = "{abs({x})}";
    let mut req = request(proto);
    req.analysis_mode = Some("function".to_owned());
    let failed = ffi_solve(&req);
    assert!(!failed.ok, "expected function analysis error for {proto}");
    let fn_hint = action(&failed, "function");
    assert!(fn_hint.active);
    assert!(fn_hint.patch.clear_analysis_mode);
    assert!(fn_hint.patch.analysis_mode.is_none());

    let restored = apply_on(req, fn_hint);
    assert_ok(&restored);
    assert!(!action(&restored, "function").active);
}

#[test]
fn active_analysis_and_method_chips_emit_clear_flags() {
    let applied = apply(FUNCTION_EQ, action(&solve(FUNCTION_EQ), "function"));
    assert_ok(&applied);
    let active_fn = action(&applied, "function");
    assert!(active_fn.active);
    assert!(active_fn.patch.clear_analysis_mode);
    assert!(active_fn.patch.analysis_mode.is_none());

    let matrix_det = apply(MATRIX, action(&solve(MATRIX), "matrix_det"));
    assert_ok(&matrix_det);
    let active_det = action(&matrix_det, "matrix_det");
    assert!(active_det.active);
    assert!(active_det.patch.clear_method);
    assert!(active_det.patch.method.is_none());
}
