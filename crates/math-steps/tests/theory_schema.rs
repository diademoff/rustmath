//! Theory-card schema, loader, and audit harness tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_steps::{Catalog, TheoryCatalog, audit_theory_cards};

fn card(id: &str, formula: &str, en: &str, ru: &str, before: &str, after: &str) -> String {
    format!(
        "\"{id}\":{{\"formula\":\"{formula}\",\"text\":{{\"en\":\"{en}\",\"ru\":\"{ru}\"}},\"example\":{{\"before\":\"{before}\",\"after\":\"{after}\"}}}}"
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
fn builtin_has_three_seed_cards() {
    assert_eq!(TheoryCatalog::builtin().len(), 3);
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
fn builtin_require_complete_reports_missing() {
    let errors = audit_theory_cards(TheoryCatalog::builtin(), true);
    assert_eq!(errors.len(), 93);
    assert!(has(&errors, "missing theory card"));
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
        "ARG1 / ARG1 = 1",
        "en",
        "ru",
        "{frac({x},{x})}",
        "{1}",
    );
    assert!(TheoryCatalog::from_json(&wrap(&raw)).is_ok());
}

#[test]
fn valid_two_placeholder_card_parses() {
    let raw = card(
        "combine_linear_terms",
        "ARG1 + ARG2",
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
fn arg_out_of_range_rejected() {
    let raw = wrap(&card(
        "reduce_fraction",
        "ARG1 / ARG2 = 1",
        "en",
        "ru",
        "{frac({x},{x})}",
        "{1}",
    ));
    assert!(has(&audit(&raw, false), "arity"), "{raw}");
}

#[test]
fn arg_zero_rejected() {
    let raw = wrap(&card("add_int", "ARG0 + 0 = 0", "en", "ru", "{2+0}", "{2}"));
    assert!(has(&audit(&raw, false), "ARG0"), "{raw}");
}

#[test]
fn arg_missing_index_rejected() {
    let raw = wrap(&card(
        "combine_linear_terms",
        "ARG1",
        "en",
        "ru",
        "{2x+3x=0}",
        "{5x=0}",
    ));
    assert!(has(&audit(&raw, false), "arity"), "{raw}");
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
fn forged_quad_rejected() {
    let raw = wrap(&card(
        "quad_formula_two_real",
        "quadratic formula",
        "en",
        "ru",
        "{x^2-2x-1=0}",
        "{x=999}",
    ));
    assert!(has(&audit(&raw, false), "does not verify"), "{raw}");
}

#[test]
fn rule_mismatch_rejected() {
    let raw = wrap(&card(
        "add_int",
        "a + 0 = a",
        "en",
        "ru",
        "{x^2-2x-1=0}",
        "{x^2-2x-1=0}",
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
fn malformed_json_rejected() {
    assert!(TheoryCatalog::from_json("{not json").is_err());
}
