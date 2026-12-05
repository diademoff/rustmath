//! Host integration tests for Milestone 4 FFI DTOs.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, SolveRequest, SolveResponse, ffi_solve, ffi_solve_json};

fn req(protocol: &str, locale: LocaleDto) -> SolveRequest {
    SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    }
}

fn assert_ok(response: &SolveResponse) {
    assert!(response.ok, "expected ok, got: {:?}", response.error);
    assert!(response.verify.passed);
}

#[test]
fn ffi_complex_arith_en_and_ru() {
    let en = ffi_solve(&req("{(1+2*imag({}))+(3+4*imag({}))}", LocaleDto::En));
    let ru = ffi_solve(&req("{(1+2*imag({}))+(3+4*imag({}))}", LocaleDto::Ru));
    assert_ok(&en);
    assert_ok(&ru);
    assert_eq!(en.method_id, "complex_arith");
    assert_eq!(en.answer, "4 + 6*i");
    assert_eq!(ru.answer, "4 + 6*i");
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn ffi_complex_polar_mode() {
    let mut r = req("{(1+imag({}))}", LocaleDto::En);
    r.analysis_mode = Some("polar".to_owned());
    let res = ffi_solve(&r);
    assert_ok(&res);
    assert_eq!(res.method_id, "complex_polar");
    assert!(res.answer.contains("modulus") || res.answer.contains("polar"));
    r.locale = LocaleDto::Ru;
    let ru = ffi_solve(&r);
    assert_ok(&ru);
    assert!(ru.answer.contains("модуль") || ru.answer.contains("полярная"));
}

#[test]
fn ffi_complex_roots_with_allow_complex() {
    let mut r = req("{x^2+1=0}", LocaleDto::En);
    r.allow_complex = true;
    let res = ffi_solve(&r);
    assert_ok(&res);
    assert_eq!(res.method_id, "complex_poly_roots");
    assert_eq!(res.verify.overall_confidence, "proved");
}

#[test]
fn ffi_combinatorics_and_binomial() {
    let res = ffi_solve(&req("{factorial({5})}", LocaleDto::En));
    assert_ok(&res);
    assert_eq!(res.method_id, "combinatorics_eval");
    assert_eq!(res.answer, "120");
    let mut b = req("{(x+1)^2}", LocaleDto::Ru);
    b.method = Some("binomial_expansion".to_owned());
    let binom = ffi_solve(&b);
    assert_ok(&binom);
    assert_eq!(binom.method_id, "binomial_expansion");
}

#[test]
fn ffi_matrix_det_and_eigen() {
    let det = ffi_solve(&req(
        "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}",
        LocaleDto::En,
    ));
    assert_ok(&det);
    assert_eq!(det.method_id, "matrix_det");
    assert_eq!(det.answer, "-2");
    let mut e = req(
        "{mat({mat_row({2},{0})},{mat_row({0},{3})})}",
        LocaleDto::En,
    );
    e.method = Some("matrix_eigen".to_owned());
    let eigen = ffi_solve(&e);
    assert_ok(&eigen);
    assert_eq!(eigen.method_id, "matrix_eigen");
    assert!(eigen.answer.contains("eigenvalue"));
    assert!(eigen.alternative_forms.is_empty());
}

#[test]
fn ffi_series_finite_convergence_radius() {
    let finite = ffi_solve(&req("{sigma_def({i},{1},{5},{i})}", LocaleDto::En));
    assert_ok(&finite);
    assert_eq!(finite.method_id, "sum_finite");
    assert_eq!(finite.answer, "15");
    let conv = ffi_solve(&req(
        "{sigma_def({n},{1},{inf},{frac({1},{n^2})})}",
        LocaleDto::Ru,
    ));
    assert_ok(&conv);
    assert_eq!(conv.method_id, "series_convergence");
    assert!(conv.answer.contains("сходится абсолютно"));
    assert!(!conv.answer.to_lowercase().contains("доказано"));
    let radius = ffi_solve(&req("{sigma_def({n},{0},{inf},{x^n})}", LocaleDto::En));
    assert_ok(&radius);
    assert_eq!(radius.method_id, "series_radius");
    assert!(radius.answer.contains("radius"));
}

#[test]
fn ffi_conic_mode_en_and_ru() {
    let mut r = req("{x^2+y^2-1=0}", LocaleDto::En);
    r.analysis_mode = Some("conic".to_owned());
    let en = ffi_solve(&r);
    assert_ok(&en);
    assert_eq!(en.method_id, "conic_classify");
    assert!(en.answer.contains("circle"));
    r.locale = LocaleDto::Ru;
    let ru = ffi_solve(&r);
    assert_ok(&ru);
    assert!(ru.answer.contains("окружность"));
}

#[test]
fn ffi_function_mode_en_and_ru() {
    let mut r = req("{x^2-2*x+1}", LocaleDto::En);
    r.analysis_mode = Some("function".to_owned());
    let en = ffi_solve(&r);
    assert_ok(&en);
    assert_eq!(en.method_id, "function_analyze");
    assert!(en.answer.contains("critical points"));
    r.locale = LocaleDto::Ru;
    let ru = ffi_solve(&r);
    assert_ok(&ru);
    assert!(ru.answer.contains("критические точки"));
}

#[test]
fn ffi_ode_forms_and_completeness() {
    let explicit = ffi_solve(&req("{derivation_diff({x},{y})=y}", LocaleDto::En));
    assert_ok(&explicit);
    assert_eq!(explicit.method_id, "ode_first_order");
    assert!(explicit.answer.contains("explicit solution"));
    assert!(explicit.answer.contains("sound only"));
    assert!(explicit.answer.contains("singular solutions"));
    let ru = ffi_solve(&req("{derivation_diff({x},{y})=y}", LocaleDto::Ru));
    assert_ok(&ru);
    assert!(ru.answer.contains("явное решение"));
    assert!(ru.answer.contains("особые решения"));
}

#[test]
fn ffi_json_bridge_accepts_m4_fields() {
    let raw =
        ffi_solve_json(r#"{"protocol_input":"{x^2+1=0}","locale":"en","allow_complex":true}"#);
    let res: SolveResponse = serde_json::from_str(&raw).unwrap();
    assert_ok(&res);
    assert_eq!(res.method_id, "complex_poly_roots");
    let raw = ffi_solve_json(
        r#"{"protocol_input":"{x^2+y^2-1=0}","locale":"ru","analysis_mode":"conic"}"#,
    );
    let res: SolveResponse = serde_json::from_str(&raw).unwrap();
    assert_ok(&res);
    assert_eq!(res.method_id, "conic_classify");
    let raw = ffi_solve_json(
        r#"{"protocol_input":"{x^2+y^2-1=0}","locale":"en","analysis_mode":"bogus"}"#,
    );
    let res: SolveResponse = serde_json::from_str(&raw).unwrap();
    assert!(!res.ok);
}

#[test]
fn ffi_method_mismatch_and_conflicts_map_to_errors() {
    let mut r = req("{x^2+1=0}", LocaleDto::En);
    r.method = Some("matrix_det".to_owned());
    let res = ffi_solve(&r);
    assert!(!res.ok);
    assert!(
        res.error
            .unwrap()
            .detail
            .contains("method_problem_mismatch")
    );
    let mut c = req("{x^2+y^2-1=0}", LocaleDto::En);
    c.analysis_mode = Some("conic".to_owned());
    c.area_mode = true;
    assert!(!ffi_solve(&c).ok);
}

#[test]
fn ffi_m1_m3_requests_unchanged() {
    let linear = ffi_solve(&req("{2x+3=7}", LocaleDto::En));
    assert_ok(&linear);
    assert_eq!(linear.answer, "2");
    let trig = ffi_solve(&req("{sin({frac({pi},{6})})}", LocaleDto::En));
    assert_ok(&trig);
    assert_eq!(trig.answer, "1/2");
    let numeric = ffi_solve(&req("{lim({inf},{(1+frac({1},{x}))^x})}", LocaleDto::Ru));
    assert_ok(&numeric);
    assert_eq!(numeric.verify.overall_confidence, "numeric");
    assert!(
        !numeric
            .verify
            .confidence_label
            .to_lowercase()
            .contains("доказано")
    );
}
