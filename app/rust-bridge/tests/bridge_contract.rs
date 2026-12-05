#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{ErrorCodeDto, ParseResponse, SolveResponse};
use rustmath_bridge::{bridge_version, parse_json, solve_json};

#[test]
fn bridge_version_is_non_empty() {
    assert!(!bridge_version().is_empty());
}

#[test]
fn solve_json_quadratic_en_and_ru() {
    let en_raw = solve_json(r#"{"protocol_input":"{x^2-5x+6=0}","locale":"en"}"#);
    let en: SolveResponse = serde_json::from_str(&en_raw).unwrap();
    assert!(en.ok);
    assert_eq!(en.answer, "2, 3");
    assert_eq!(en.alternatives.len(), 1);
    assert!(en.verify.passed);

    let ru_raw = solve_json(r#"{"protocol_input":"{x^2-5x+6=0}","locale":"ru"}"#);
    let ru: SolveResponse = serde_json::from_str(&ru_raw).unwrap();
    assert!(ru.ok);
    assert_eq!(ru.answer, "2, 3");
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn solve_json_three_story_fraction_with_cube_root() {
    let raw =
        solve_json(r#"{"protocol_input":"{frac({root({3},{frac({8},{1})})},{2})}","locale":"en"}"#);
    let resp: SolveResponse = serde_json::from_str(&raw).unwrap();
    assert!(resp.ok, "unexpected error: {:?}", resp.error);
    assert_eq!(resp.answer, "1");
}

#[test]
fn parse_json_valid_and_malformed() {
    let ok_raw = parse_json("{frac({root({3},{frac({a+b},{c})})},{d})}");
    let ok_resp: ParseResponse = serde_json::from_str(&ok_raw).unwrap();
    assert!(ok_resp.ok);
    assert_eq!(ok_resp.node_kind.as_deref(), Some("FRACTION"));
    assert!(!ok_resp.contains_opaque);

    let err_raw = parse_json("{2x+");
    let err_resp: ParseResponse = serde_json::from_str(&err_raw).unwrap();
    assert!(!err_resp.ok);
    assert_eq!(err_resp.error.unwrap().code, ErrorCodeDto::ParseError);
}

#[test]
fn solve_json_needs_assumption_and_recovery() {
    let need_raw = solve_json(r#"{"protocol_input":"{x^2>a}","locale":"en"}"#);
    let need: SolveResponse = serde_json::from_str(&need_raw).unwrap();
    assert!(!need.ok);
    let err = need.error.unwrap();
    assert_eq!(err.code, ErrorCodeDto::NeedsAssumption);
    assert!(err.detail.contains('x'));

    let resolved_raw = solve_json(r#"{"protocol_input":"{x^2>a}","target_var":"x","locale":"ru"}"#);
    let resolved: SolveResponse = serde_json::from_str(&resolved_raw).unwrap();
    assert!(resolved.ok);
    assert!(resolved.verify.passed);
}
