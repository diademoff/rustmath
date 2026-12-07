#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{ErrorCodeDto, ParseResponse, SolveResponse, StepCardDto};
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
    assert_eq!(en.alternatives.len(), 3);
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

fn resolve_why<'a>(
    response: &'a SolveResponse,
    step: &'a StepCardDto,
) -> Option<&'a math_ffi::dto::TheoryCardDto> {
    step.why_id
        .as_deref()
        .and_then(|id| response.theory_cards.get(id))
        .or(step.why.as_ref())
}

#[test]
fn solve_json_steps_carry_localized_why_cards() {
    let en_raw = solve_json(r#"{"protocol_input":"{x^2-5x+6=0}","locale":"en"}"#);
    let en: SolveResponse = serde_json::from_str(&en_raw).unwrap();
    assert!(en.ok);
    assert!(!en.steps.is_empty());
    let mut en_cards = 0;
    for step in &en.steps {
        let Some(why) = resolve_why(&en, step) else {
            continue;
        };
        en_cards += 1;
        assert_eq!(why.rule_id, step.rule_id);
        assert!(!why.explanation.is_empty());
        assert!(!why.formula.is_empty());
        assert!(!why.example_after.starts_with('{'));
    }
    assert!(en_cards > 0, "english steps must expose why cards");

    let ru_raw = solve_json(r#"{"protocol_input":"{x^2-5x+6=0}","locale":"ru"}"#);
    let ru: SolveResponse = serde_json::from_str(&ru_raw).unwrap();
    assert!(ru.ok);
    let localized = en
        .steps
        .iter()
        .zip(&ru.steps)
        .any(|(lhs, rhs)| match (resolve_why(&en, lhs), resolve_why(&ru, rhs)) {
            (Some(lhs), Some(rhs)) => lhs.explanation != rhs.explanation,
            _ => false,
        });
    assert!(
        localized,
        "RU and EN theory cards must be localized differently"
    );
}

#[test]
fn bridge_json_round_trips_why_cards() {
    let raw = solve_json(r#"{"protocol_input":"{2x+3=7}","locale":"ru"}"#);
    let response: SolveResponse = serde_json::from_str(&raw).unwrap();
    let encoded = serde_json::to_string(&response).unwrap();
    assert!(encoded.contains("\"theory_cards\""));
    let decoded: SolveResponse = serde_json::from_str(&encoded).unwrap();
    assert_eq!(decoded, response);
}

#[test]
fn bridge_json_accepts_legacy_steps_without_why() {
    let raw = r#"{
        "index": 0,
        "rule_id": "linear_standard",
        "explain_key": "rel_move_const",
        "text": "Move the constant",
        "before": "2x + 3 = 7",
        "after": "2x = 4",
        "verified": true,
        "confidence": "proved",
        "confidence_label": "Symbolically proved"
    }"#;
    let step: StepCardDto = serde_json::from_str(raw).unwrap();
    assert!(step.why.is_none());
    let encoded = serde_json::to_string(&step).unwrap();
    assert!(!encoded.contains("\"why\""));
}
