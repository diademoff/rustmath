#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! Contract tests for the additive `why` theory-card DTO field.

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
    }
}

#[test]
fn quadratic_steps_expose_cards_and_plain_text_fallback() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    assert!(!response.steps.is_empty());
    assert!(
        response.steps.iter().any(|step| step.why.is_some()),
        "at least the factorable step must carry a card"
    );
    for step in &response.steps {
        assert!(!step.text.is_empty(), "step {} lost its text", step.index);
    }
}

#[test]
fn english_explanation_matches_embedded_card() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    let mapped = response
        .steps
        .iter()
        .filter_map(|step| step.why.as_ref().map(|why| (step, why)))
        .count();
    assert!(mapped > 0);
    for (step, why) in response
        .steps
        .iter()
        .filter_map(|step| step.why.as_ref().map(|why| (step, why)))
    {
        let card = card_for(&step.rule_id);
        assert_eq!(why.explanation, card.explanation);
    }
}

#[test]
fn russian_explanation_matches_embedded_card() {
    let response = solve(LINEAR, LocaleDto::Ru);
    assert_ok(&response);
    let mapped = response
        .steps
        .iter()
        .filter_map(|step| step.why.as_ref().map(|why| (step, why)))
        .count();
    assert!(mapped > 0);
    for (step, why) in response
        .steps
        .iter()
        .filter_map(|step| step.why.as_ref().map(|why| (step, why)))
    {
        let card = TheoryCatalog::builtin()
            .get(&step.rule_id)
            .unwrap_or_else(|| panic!("missing card for {}", step.rule_id));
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
        .steps
        .iter()
        .zip(&ru.steps)
        .filter(|(lhs, rhs)| {
            let (Some(lhs), Some(rhs)) = (&lhs.why, &rhs.why) else {
                return false;
            };
            lhs.explanation != rhs.explanation
        })
        .count();
    assert!(differing > 0, "EN and RU explanations must be localized");
}

#[test]
fn examples_are_rendered_as_human_expressions() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    let cards: Vec<_> = response
        .steps
        .iter()
        .filter_map(|step| step.why.as_ref())
        .collect();
    assert!(!cards.is_empty());
    for why in cards {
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
    for step in &response.steps {
        let Some(why) = step.why.as_ref() else {
            continue;
        };
        assert_eq!(why.rule_id, step.rule_id);
        assert!(!why.formula.trim().is_empty(), "{}", why.rule_id);
        assert!(!why.formula.contains("ARG0"), "{}", why.rule_id);
        assert!(!why.formula.contains("ARG1"), "{}", why.rule_id);
        assert!(!why.formula.contains("ARG9"), "{}", why.rule_id);
    }
}

#[test]
fn why_round_trips_through_json() {
    let response = solve(QUADRATIC, LocaleDto::Ru);
    assert_ok(&response);
    let raw = serde_json::to_string(&response).expect("serialize");
    assert!(
        raw.contains("\"why\""),
        "why must be serialized when present"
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
}

#[test]
fn alternative_steps_carry_localized_cards() {
    let response = solve(QUADRATIC, LocaleDto::Ru);
    assert_ok(&response);
    assert!(!response.alternatives.is_empty());
    let mut mapped = 0;
    for alternative in &response.alternatives {
        for step in &alternative.steps {
            let Some(why) = step.why.as_ref() else {
                continue;
            };
            mapped += 1;
            let card = TheoryCatalog::builtin()
                .get(&step.rule_id)
                .unwrap_or_else(|| panic!("missing card for {}", step.rule_id));
            assert_eq!(why.explanation, card.text_ru);
        }
    }
    assert!(mapped > 0, "alternatives must expose theory cards");
}
