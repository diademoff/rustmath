#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! Contract tests for theory-card deduplication and v1 compatibility.

use math_ffi::dto::TheoryCardDto;
use math_ffi::{LocaleDto, SolveRequest, SolveResponse, StepCardDto, ffi_solve};
use math_steps::TheoryCatalog;

const QUADRATIC: &str = "{x^2-5x+6=0}";
const LINEAR: &str = "{2x+3=7}";

fn solve(protocol: &str, locale: LocaleDto) -> SolveResponse {
    let request = SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    };
    ffi_solve(&request)
}

fn assert_ok(response: &SolveResponse) {
    assert!(response.ok, "expected ok, got {:?}", response.error);
    assert!(response.error.is_none());
}

fn card_for(rule_id: &str) -> TheoryCardDto {
    let card = TheoryCatalog::builtin()
        .get(rule_id)
        .unwrap_or_else(|| panic!("missing embedded card for {rule_id}"));
    TheoryCardDto {
        rule_id: card.rule_id.clone(),
        formula: card.formula.clone(),
        explanation: card.text_en.clone(),
        example_before: card.example_before.clone(),
        example_after: card.example_after.clone(),
        ..TheoryCardDto::default()
    }
}

fn assert_steps_reference_map(response: &SolveResponse) {
    assert!(
        !response.theory_cards.is_empty(),
        "shared map must be filled"
    );
    for step in &response.steps {
        match step.why_id.as_deref() {
            Some(rule_id) => {
                assert!(
                    response.theory_cards.contains_key(rule_id),
                    "missing deduplicated card for {rule_id}"
                );
                assert!(
                    step.why.is_none(),
                    "deduplicated step {} must drop its inline card",
                    step.index
                );
            }
            None => assert!(step.why.is_none(), "step {} has no card", step.index),
        }
    }
}

#[test]
fn quadratic_steps_expose_cards_and_plain_text_fallback() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    assert!(!response.steps.is_empty());
    assert_steps_reference_map(&response);
    for step in &response.steps {
        assert!(!step.text.is_empty(), "step {} lost its text", step.index);
    }
}

#[test]
fn english_explanation_matches_embedded_card() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    assert!(!response.theory_cards.is_empty());
    for (rule_id, why) in &response.theory_cards {
        assert_eq!(why.explanation, card_for(rule_id).explanation);
    }
}

#[test]
fn russian_explanation_matches_embedded_card() {
    let response = solve(LINEAR, LocaleDto::Ru);
    assert_ok(&response);
    assert!(!response.theory_cards.is_empty());
    for (rule_id, why) in &response.theory_cards {
        let card = TheoryCatalog::builtin()
            .get(rule_id)
            .unwrap_or_else(|| panic!("missing card for {rule_id}"));
        assert_eq!(why.explanation, card.text_ru);
    }
}

#[test]
fn english_and_russian_explanations_differ() {
    let en = solve(QUADRATIC, LocaleDto::En);
    let ru = solve(QUADRATIC, LocaleDto::Ru);
    assert_ok(&en);
    assert_ok(&ru);
    assert_eq!(en.steps.len(), ru.steps.len());
    let differing = en
        .theory_cards
        .iter()
        .filter(|(rule_id, card)| {
            ru.theory_cards
                .get(*rule_id)
                .is_some_and(|other| other.explanation != card.explanation)
        })
        .count();
    assert!(differing > 0, "EN and RU explanations must be localized");
}

#[test]
fn examples_are_rendered_as_human_expressions() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    assert!(!response.theory_cards.is_empty());
    for why in response.theory_cards.values() {
        assert!(!why.example_before.starts_with('{'), "{}", why.rule_id);
        assert!(!why.example_after.starts_with('{'), "{}", why.rule_id);
        assert!(!why.example_before.contains("frac("), "{}", why.rule_id);
        assert!(!why.example_after.contains("mat_row("), "{}", why.rule_id);
    }
}

#[test]
fn formula_and_rule_metadata_are_populated() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    for (rule_id, why) in &response.theory_cards {
        assert_eq!(rule_id, &why.rule_id);
        assert!(!why.formula.trim().is_empty(), "{rule_id}");
        assert!(!why.formula.contains("ARG0"), "{rule_id}");
        assert!(!why.formula.contains("ARG1"), "{rule_id}");
        assert!(!why.formula.contains("ARG9"), "{rule_id}");
    }
}

#[test]
fn why_cards_round_trip_through_json() {
    let response = solve(QUADRATIC, LocaleDto::Ru);
    assert_ok(&response);
    let raw = serde_json::to_string(&response).expect("serialize");
    assert!(
        raw.contains("\"theory_cards\""),
        "shared map must be serialized"
    );
    let decoded: SolveResponse = serde_json::from_str(&raw).expect("deserialize");
    assert_eq!(decoded, response);
}

#[test]
fn missing_why_is_omitted_from_json() {
    let step = StepCardDto {
        rule_id: "add_int".to_owned(),
        ..StepCardDto::default()
    };
    let raw = serde_json::to_string(&step).expect("serialize");
    assert!(!raw.contains("\"why\""), "None why must be omitted: {raw}");
}

#[test]
fn legacy_step_json_without_why_decodes_to_none() {
    let raw = r#"{
        "index": 0,
        "rule_id": "add_int",
        "explain_key": "add_int",
        "text": "Add the integers",
        "before": "2 + 3",
        "after": "5",
        "verified": true,
        "confidence": "proved",
        "confidence_label": "Symbolically proved"
    }"#;
    let step: StepCardDto = serde_json::from_str(raw).expect("deserialize legacy step");
    assert!(step.why.is_none());
    assert!(step.why_id.is_none());
    assert!(step.title_spans.is_empty());
}

#[test]
fn legacy_v1_response_with_inline_why_decodes() {
    let raw = r#"{
        "ok": true,
        "problem": "2x + 3 = 7",
        "method_id": "linear_standard",
        "method_label": "Linear equation",
        "answer": "2",
        "domain": "real numbers",
        "steps": [{
            "index": 0,
            "rule_id": "rel_move_const",
            "explain_key": "rel_move_const",
            "text": "Move the constant",
            "before": "2x + 3 = 7",
            "after": "2x = 4",
            "verified": true,
            "confidence": "proved",
            "why": {
                "rule_id": "rel_move_const",
                "formula": "a + b = c -> a = c - b",
                "explanation": "Move a term to the other side",
                "example_before": "x + 1 = 2",
                "example_after": "x = 1"
            }
        }],
        "alternatives": [],
        "verify": {"passed": true, "step_count": 1, "overall_confidence": "proved"},
        "error": null
    }"#;
    let response: SolveResponse = serde_json::from_str(raw).expect("deserialize v1 payload");
    assert!(response.ok);
    assert!(response.theory_cards.is_empty());
    assert!(response.available_actions.is_empty());
    assert!(!response.is_preview);
    assert_eq!(response.alternative_eligible_count, 0);
    let step = response.steps.first().expect("step");
    assert!(step.why.is_some());
    assert!(step.why_id.is_none());
}

#[test]
fn fallback_error_payload_decodes_with_defaults() {
    let raw = r#"{"ok":false,"problem":"","method_id":"","method_label":"","answer":"","domain":"","steps":[],"alternatives":[],"verify":{"passed":false,"step_count":0,"overall_confidence":"none"},"error":{"code":"internal_render_error","message":"Internal error","detail":"serialization failed"}}"#;
    let response: SolveResponse = serde_json::from_str(raw).expect("deserialize fallback");
    assert!(!response.ok);
    assert!(response.error.is_some());
    assert!(response.theory_cards.is_empty());
    assert!(response.available_actions.is_empty());
    assert!(!response.is_preview);
    assert_eq!(response.verify.step_count, 0);
}

#[test]
fn alternative_steps_carry_localized_cards() {
    let response = solve(QUADRATIC, LocaleDto::Ru);
    assert_ok(&response);
    assert!(!response.alternatives.is_empty());
    let mut mapped = 0;
    for alternative in &response.alternatives {
        for step in &alternative.steps {
            let Some(rule_id) = step.why_id.as_deref() else {
                assert!(step.why.is_none());
                continue;
            };
            mapped += 1;
            let card = response
                .theory_cards
                .get(rule_id)
                .unwrap_or_else(|| panic!("missing card for {rule_id}"));
            assert!(step.why.is_none(), "alternative steps must deduplicate");
            assert_eq!(card.explanation, card_for_ru(rule_id));
        }
    }
    assert!(mapped > 0, "alternatives must reference theory cards");
}

#[test]
fn kernel_rules_and_additive_tex_spans_populate() {
    let frac = solve("{frac({2},{3})+frac({5},{6})}", LocaleDto::Ru);
    assert_ok(&frac);
    assert!(!frac.steps.is_empty());
    let mut substantive_cards = 0usize;
    for step in &frac.steps {
        if let Some(id) = step.why_id.as_deref() {
            let card = frac.theory_cards.get(id).expect("theory card in map");
            assert!(!card.explanation_spans.is_empty());
            assert!(!card.formula_spans.is_empty());
            substantive_cards += 1;
        }
    }
    assert!(
        substantive_cards >= 2,
        "expected substantive fraction kernel theory cards"
    );
    assert!(
        !frac.alternative_form_spans.is_empty(),
        "3/2 must emit TeX alternative_form_spans"
    );

    let quad = solve(QUADRATIC, LocaleDto::Ru);
    assert_ok(&quad);
    let identify_step = quad
        .alternatives
        .iter()
        .flat_map(|alt| &alt.steps)
        .find(|step| step.rule_id == "quad_identify_coeffs")
        .expect("quad_identify_coeffs step");
    assert!(
        identify_step.why_id.is_none() && identify_step.why.is_none(),
        "trivial quad_identify_coeffs step must not emit a Why card"
    );

    let rational = solve("{frac({1},{x-1})=2}", LocaleDto::En);
    assert_ok(&rational);
    assert!(
        rational
            .domain_spans
            .iter()
            .any(|span| matches!(span, math_ffi::TextSpanDto::Math { .. })),
        "restricted domain must emit TeX math spans: {:?}",
        rational.domain_spans
    );

    let limit = solve("{lim({0},{frac({sin({x})},{x})})}", LocaleDto::En);
    assert_ok(&limit);
    let has_indeterminate_display = limit.steps.iter().any(|step| match &step.detail {
        Some(math_ffi::StepDetailDto::Calculations { lines }) => lines
            .iter()
            .any(|line| line.indeterminate_display.is_some()),
        _ => false,
    });
    assert!(
        has_indeterminate_display,
        "0/0 limit must populate indeterminate_display"
    );
}

fn card_for_ru(rule_id: &str) -> String {
    TheoryCatalog::builtin()
        .get(rule_id)
        .unwrap_or_else(|| panic!("missing card for {rule_id}"))
        .text_ru
        .clone()
}
