//! Theory-card schema, loader, and audit harness tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_steps::{Catalog, TextSpan, TheoryCatalog, audit_theory_cards};

fn card(id: &str, formula: &str, en: &str, ru: &str, before: &str, after: &str) -> String {
    format!(
        "\"{id}\":{{\"formula\":\"{formula}\",\"text\":{{\"en\":\"{en}\",\"ru\":\"{ru}\"}},\"example\":{{\"before\":\"{before}\",\"after\":\"{after}\"}}}}"
    )
}

fn conclusion_card(id: &str, formula: &str, en: &str, ru: &str, before: &str) -> String {
    format!(
        "\"{id}\":{{\"formula\":\"{formula}\",\"text\":{{\"en\":\"{en}\",\"ru\":\"{ru}\"}},\"example\":{{\"before\":\"{before}\",\"after\":null}}}}"
    )
}

fn wrap(inner: &str) -> String {
    format!("{{{inner}}}")
}

fn audit(raw: &str, complete: bool) -> Vec<String> {
    match TheoryCatalog::from_json(raw) {
        Ok(catalog) => audit_theory_cards(&catalog, complete),
        Err(detail) => vec![detail.message],
    }
}

fn has(errors: &[String], part: &str) -> bool {
    errors.iter().any(|entry| entry.contains(part))
}

#[test]
fn builtin_has_all_rule_cards() {
    assert_eq!(TheoryCatalog::builtin().len(), 124);
}

#[test]
fn builtin_lookup_add_int() {
    let card = TheoryCatalog::builtin().get("add_int").expect("seed card");
    assert_eq!(card.rule_id, "add_int");
    assert_eq!(card.example_before, "{2+0}");
    assert_eq!(card.example_after, "{2}");
}

#[test]
fn builtin_lookup_quad() {
    let card = TheoryCatalog::builtin()
        .get("quad_formula_two_real")
        .expect("seed card");
    assert_eq!(card.example_before, "{x^2-2x-1=0}");
    assert!(!card.formula.is_empty());
}

#[test]
fn builtin_lookup_deriv() {
    let card = TheoryCatalog::builtin()
        .get("deriv_basic")
        .expect("seed card");
    assert_eq!(card.example_before, "{derivation_diff({x},{x^2})}");
    assert_eq!(card.example_after, "{2x}");
}

#[test]
fn builtin_passes_lenient_audit() {
    assert!(audit_theory_cards(TheoryCatalog::builtin(), false).is_empty());
}

#[test]
fn builtin_require_complete_is_clean() {
    assert!(audit_theory_cards(TheoryCatalog::builtin(), true).is_empty());
}

#[test]
fn lookup_unknown_returns_none() {
    assert!(TheoryCatalog::builtin().get("no_such_rule").is_none());
}

#[test]
fn builtin_prose_is_distinct() {
    for (_, card) in TheoryCatalog::builtin().iter() {
        assert!(!card.text_en.trim().is_empty(), "{}", card.rule_id);
        assert!(!card.text_ru.trim().is_empty(), "{}", card.rule_id);
        assert_ne!(card.text_en, card.text_ru, "{}", card.rule_id);
    }
}

#[test]
fn iter_is_sorted_and_complete() {
    let keys: Vec<&String> = TheoryCatalog::builtin()
        .iter()
        .map(|(key, _)| key)
        .collect();
    let mut sorted = keys.clone();
    sorted.sort();
    assert_eq!(keys, sorted);
    assert_eq!(keys.len(), TheoryCatalog::builtin().len());
}

#[test]
fn empty_object_parses_to_empty_catalog() {
    let catalog = TheoryCatalog::from_json("{}").expect("empty object");
    assert!(catalog.is_empty());
    assert_eq!(catalog.len(), 0);
}

#[test]
fn valid_pattern_card_parses() {
    let raw = card(
        "reduce_fraction",
        "p / p = 1 for p != 0",
        "en",
        "ru",
        "{frac({x},{x})}",
        "{1}",
    );
    assert!(TheoryCatalog::from_json(&wrap(&raw)).is_ok());
}

#[test]
fn valid_two_variable_card_parses() {
    let raw = card(
        "combine_linear_terms",
        "a*x + b*x = (a + b)*x",
        "en",
        "ru",
        "{2x+3x=0}",
        "{5x=0}",
    );
    assert!(TheoryCatalog::from_json(&wrap(&raw)).is_ok());
}

#[test]
fn duplicate_key_rejected() {
    let one = card("add_int", "a + 0 = a", "en", "ru", "{2+0}", "{2}");
    let raw = wrap(&format!("{one},{one}"));
    let errors = audit(&raw, false);
    assert!(has(&errors, "duplicate"), "{errors:?}");
    assert!(has(&errors, "add_int"), "{errors:?}");
}

#[test]
fn empty_en_rejected() {
    let raw = wrap(&card("add_int", "a + 0 = a", "", "ru", "{2+0}", "{2}"));
    assert!(has(&audit(&raw, false), "empty English"), "{raw}");
}

#[test]
fn empty_ru_rejected() {
    let raw = wrap(&card("add_int", "a + 0 = a", "en", "   ", "{2+0}", "{2}"));
    assert!(has(&audit(&raw, false), "empty Russian"), "{raw}");
}

#[test]
fn unknown_rule_loads_but_fails_audit() {
    let raw = wrap(&card("no_such_rule", "x = x", "en", "ru", "{2+0}", "{2}"));
    assert!(TheoryCatalog::from_json(&raw).is_ok());
    assert!(has(&audit(&raw, false), "unknown rule id"), "{raw}");
}

#[test]
fn arg_placeholder_in_formula_rejected() {
    let raw = wrap(&card(
        "reduce_fraction",
        "ARG1 / ARG2 = 1",
        "en",
        "ru",
        "{frac({x},{x})}",
        "{1}",
    ));
    assert!(has(&audit(&raw, false), "generic"), "{raw}");
}

#[test]
fn arg_zero_in_formula_rejected() {
    let raw = wrap(&card("add_int", "ARG0 + 0 = 0", "en", "ru", "{2+0}", "{2}"));
    assert!(has(&audit(&raw, false), "generic"), "{raw}");
}

#[test]
fn arg_placeholder_in_prose_rejected() {
    let raw = wrap(&card(
        "combine_linear_terms",
        "a*x + b*x = (a + b)*x",
        "ARG1 is a coefficient",
        "ru",
        "{2x+3x=0}",
        "{5x=0}",
    ));
    assert!(has(&audit(&raw, false), "generic"), "{raw}");
}

#[test]
fn identical_prose_rejected() {
    let raw = wrap(&card(
        "add_int",
        "a + 0 = a",
        "same",
        "same",
        "{2+0}",
        "{2}",
    ));
    assert!(TheoryCatalog::from_json(&raw).is_ok());
    assert!(has(&audit(&raw, false), "match"), "{raw}");
}

#[test]
fn invalid_before_protocol_rejected() {
    let raw = wrap(&card("add_int", "a + 0 = a", "en", "ru", "{2+", "{2}"));
    assert!(has(&audit(&raw, false), "bad before"), "{raw}");
}

#[test]
fn invalid_after_protocol_rejected() {
    let raw = wrap(&card("add_int", "a + 0 = a", "en", "ru", "{2+0}", "{2+"));
    assert!(has(&audit(&raw, false), "bad after"), "{raw}");
}

#[test]
fn forged_add_int_rejected() {
    let raw = wrap(&card("add_int", "a + 0 = a", "en", "ru", "{2+0}", "{3}"));
    assert!(has(&audit(&raw, false), "does not rewrite"), "{raw}");
}

#[test]
fn forged_deriv_rejected() {
    let raw = wrap(&card(
        "deriv_basic",
        "d/dx(x^n)",
        "en",
        "ru",
        "{derivation_diff({x},{x^2})}",
        "{3x}",
    ));
    assert!(has(&audit(&raw, false), "does not verify"), "{raw}");
}

#[test]
fn degenerate_transform_rejected() {
    let raw = wrap(&card(
        "quad_formula_two_real",
        "quadratic formula",
        "en",
        "ru",
        "{x^2-2x-1=0}",
        "{x^2-2x-1=0}",
    ));
    assert!(has(&audit(&raw, false), "degenerate"), "{raw}");
}

#[test]
fn rule_mismatch_rejected() {
    let raw = wrap(&card(
        "add_int",
        "a + 0 = a",
        "en",
        "ru",
        "{x^2-2x-1=0}",
        "{x^2-2x-2=0}",
    ));
    assert!(has(&audit(&raw, false), "does not rewrite"), "{raw}");
}

#[test]
fn theory_card_lookup_via_catalog() {
    let catalog = Catalog::embedded().expect("catalog");
    let card = catalog.theory_card("add_int").expect("card");
    assert_eq!(card.rule_id, "add_int");
    assert_eq!(card.example_after, "{2}");
}

#[test]
fn theory_card_missing_is_none() {
    let catalog = Catalog::embedded().expect("catalog");
    assert!(catalog.theory_card("no_such_rule").is_none());
}

#[test]
fn error_message_mentions_rule() {
    let one = card("add_int", "a + 0 = a", "en", "ru", "{2+0}", "{2}");
    let raw = wrap(&format!("{one},{one}"));
    match TheoryCatalog::from_json(&raw) {
        Ok(_) => panic!("duplicate must fail"),
        Err(detail) => assert!(detail.message.contains("add_int"), "{detail:?}"),
    }
}

#[test]
fn conclusion_card_without_after_parses() {
    let raw = wrap(&conclusion_card(
        "abs_eq_split_cases",
        "|a| = c with c >= 0 gives a = c or a = -c",
        "An absolute value splits into two signed cases.",
        "Модуль распадается на два случая со знаком.",
        "{abs({x})=3}",
    ));
    let catalog = TheoryCatalog::from_json(&raw).expect("conclusion card");
    let card = catalog.get("abs_eq_split_cases").expect("card");
    assert!(card.example_after_display.is_none());
    assert!(!card.example_after_spans_en.is_empty());
    assert!(!card.example_after_spans_ru.is_empty());
    assert_ne!(card.example_after, card.example_before);
}

#[test]
fn formula_spans_load_from_protocols() {
    let raw = r#"{"add_int":{"formula":"a + 0 = a","formula_spans_en":[{"k":"math","proto":"{a+0=a}"},{"k":"text","text":" identity"}],"formula_spans_ru":[{"k":"math","proto":"{a+0=a}"},{"k":"text","text":" тождество"}],"text":{"en":"en","ru":"ru"},"example":{"before":"{2+0}","after":"{2}"}}}"#;
    let catalog = TheoryCatalog::from_json(raw).expect("spans card");
    let card = catalog.get("add_int").expect("card");
    assert_eq!(card.formula_spans_en.len(), 2);
    assert!(matches!(card.formula_spans_en[0], TextSpan::Math { .. }));
    assert!(matches!(card.formula_spans_en[1], TextSpan::Text { .. }));
    assert_ne!(card.formula_spans_en, card.formula_spans_ru);
}

#[test]
fn formula_spans_fall_back_to_formula_text() {
    let raw = wrap(&card("add_int", "a + 0 = a", "en", "ru", "{2+0}", "{2}"));
    let catalog = TheoryCatalog::from_json(&raw).expect("fallback card");
    let card = catalog.get("add_int").expect("card");
    assert_eq!(card.formula_spans_en, vec![TextSpan::text("a + 0 = a")]);
    assert_eq!(card.formula_spans_ru, vec![TextSpan::text("a + 0 = a")]);
}

#[test]
fn malformed_json_rejected() {
    assert!(TheoryCatalog::from_json("{not json").is_err());
}
