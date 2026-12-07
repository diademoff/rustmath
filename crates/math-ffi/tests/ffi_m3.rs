//! Host integration tests for Milestone 3 calculus FFI DTOs.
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
fn ffi_trig_exact_en_and_ru() {
    let en = ffi_solve(&req("{sin({frac({pi},{6})})}", LocaleDto::En));
    let ru = ffi_solve(&req("{sin({frac({pi},{6})})}", LocaleDto::Ru));
    assert_ok(&en);
    assert_ok(&ru);
    assert_eq!(en.method_id, "trig_standard");
    assert_eq!(en.answer, "1/2");
    assert_eq!(en.verify.overall_confidence, "proved");
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn ffi_derivative_and_deriv_order_option() {
    let mut r = req("{x^4}", LocaleDto::En);
    r.deriv_order = Some(2);
    let res = ffi_solve(&r);
    assert_ok(&res);
    assert_eq!(res.method_id, "deriv_higher_order");
    assert_eq!(res.verify.overall_confidence, "proved");
}

#[test]
fn ffi_limit_proved_and_numeric_transparency() {
    let proved = ffi_solve(&req("{lim({0},{frac({sin({x})},{x})})}", LocaleDto::En));
    assert_ok(&proved);
    assert_eq!(proved.answer, "1");
    assert_eq!(proved.verify.overall_confidence, "proved");

    let numeric_en = ffi_solve(&req("{lim({inf},{(1+frac({1},{x}))^x})}", LocaleDto::En));
    assert_ok(&numeric_en);
    assert_eq!(numeric_en.verify.overall_confidence, "numeric");
    assert!(
        !numeric_en
            .verify
            .confidence_label
            .to_lowercase()
            .contains("proved")
    );

    let numeric_ru = ffi_solve(&req("{lim({inf},{(1+frac({1},{x}))^x})}", LocaleDto::Ru));
    assert_ok(&numeric_ru);
    assert_eq!(numeric_ru.verify.overall_confidence, "numeric");
    assert!(
        !numeric_ru
            .verify
            .confidence_label
            .to_lowercase()
            .contains("доказано")
    );
}

#[test]
fn ffi_diverges_limit_localized_en_and_ru() {
    let en = ffi_solve(&req("{lim({0},{frac({1},{x})})}", LocaleDto::En));
    let ru = ffi_solve(&req("{lim({0},{frac({1},{x})})}", LocaleDto::Ru));
    assert_ok(&en);
    assert_ok(&ru);
    assert_eq!(en.answer, "Does not exist");
    assert_eq!(ru.answer, "Не существует");
}

#[test]
fn ffi_indefinite_integral_en_and_ru() {
    let en = ffi_solve(&req("{integral({x*\\e^x})}", LocaleDto::En));
    let ru = ffi_solve(&req("{integral({x*\\e^x})}", LocaleDto::Ru));
    assert_ok(&en);
    assert_ok(&ru);
    assert!(en.answer.ends_with("+ C"));
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn ffi_definite_integral_and_eval_bar() {
    let def = ffi_solve(&req("{integral_def({0},{2},{x^2})}", LocaleDto::En));
    assert_ok(&def);
    assert_eq!(def.answer, "8/3");
    assert_eq!(def.verify.overall_confidence, "proved");

    let bar = ffi_solve(&req("{integralrightdash({x^2},{0},{1})}", LocaleDto::Ru));
    assert_ok(&bar);
    assert_eq!(bar.answer, "1");
}

#[test]
fn ffi_improper_integral_convergent_and_divergent() {
    let conv = ffi_solve(&req(
        "{integral_def({1},{inf},{frac({1},{x^2})})}",
        LocaleDto::En,
    ));
    assert_ok(&conv);
    assert_eq!(conv.answer, "1");

    let div = ffi_solve(&req(
        "{integral_def({1},{inf},{frac({1},{x})})}",
        LocaleDto::En,
    ));
    assert_ok(&div);
    assert_eq!(div.answer, "+∞");
    assert_eq!(div.verify.overall_confidence, "numeric");
}

#[test]
fn ffi_area_mode_option_en_and_ru() {
    let mut r = req("{integral_def({-1},{1},{x^3})}", LocaleDto::En);
    r.area_mode = true;
    let en = ffi_solve(&r);
    assert_ok(&en);
    assert_eq!(en.method_id, "area_split_zeros");
    assert_eq!(en.answer, "1/2");
    assert_eq!(en.verify.overall_confidence, "proved");

    r.locale = LocaleDto::Ru;
    let ru = ffi_solve(&r);
    assert_ok(&ru);
    assert_eq!(ru.answer, "1/2");
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn ffi_solve_json_accepts_area_mode_and_deriv_order() {
    let area_raw = ffi_solve_json(
        r#"{"protocol_input":"{integral_def({-2},{2},{x^2-1})}","locale":"ru","area_mode":true}"#,
    );
    let area: SolveResponse = serde_json::from_str(&area_raw).unwrap();
    assert_ok(&area);
    assert_eq!(area.answer, "4");

    let deriv_raw = ffi_solve_json(r#"{"protocol_input":"{x^3}","locale":"en","deriv_order":2}"#);
    let deriv: SolveResponse = serde_json::from_str(&deriv_raw).unwrap();
    assert_ok(&deriv);
    assert_eq!(deriv.method_id, "deriv_higher_order");
}

#[test]
fn ffi_solve_json_keeps_m1_m2_requests_backward_compatible() {
    let raw = ffi_solve_json(r#"{"protocol_input":"{2x+3=7}","locale":"en"}"#);
    let res: SolveResponse = serde_json::from_str(&raw).unwrap();
    assert_ok(&res);
    assert_eq!(res.answer, "2");
    assert_eq!(res.verify.overall_confidence, "proved");
}

#[test]
fn ffi_method_forwarding_supports_m3_methods() {
    let mut r = req("{integral({frac({1},{x^2-1})})}", LocaleDto::En);
    r.method = Some("integral_partial_fractions".to_owned());
    let res = ffi_solve(&r);
    assert_ok(&res);
    assert_eq!(res.method_id, "integral_partial_fractions");
}

#[test]
fn ffi_interior_pole_maps_to_out_of_scope_error() {
    let res = ffi_solve(&req(
        "{integral_def({-1},{1},{frac({1},{x^2})})}",
        LocaleDto::Ru,
    ));
    assert!(!res.ok);
    assert_eq!(res.verify.confidence_label, "Не проверено");
    let err = res.error.unwrap();
    assert_eq!(err.detail, "interior_singularity");
}

#[test]
fn ffi_step_confidence_label_and_option_bounds() {
    let num = ffi_solve(&req("{lim({inf},{(1+frac({1},{x}))^x})}", LocaleDto::Ru));
    assert_ok(&num);
    assert_eq!(num.verify.overall_confidence, "numeric");
    assert_eq!(num.steps[0].confidence, "proved");
    let last = num.steps.last().expect("numeric limit has final step");
    assert_eq!(last.confidence, "numeric");
    assert!(!last.confidence_label.to_lowercase().contains("доказано"));
    assert!(!num.steps[0].confidence_label.is_empty());

    let mut over = req("{x^8}", LocaleDto::En);
    over.deriv_order = Some(7);
    let over_res = ffi_solve(&over);
    assert!(!over_res.ok);
    assert_eq!(over_res.verify.confidence_label, "Unverified");

    let mut bad_area = req("{x^2}", LocaleDto::En);
    bad_area.area_mode = true;
    assert!(!ffi_solve(&bad_area).ok);
}
