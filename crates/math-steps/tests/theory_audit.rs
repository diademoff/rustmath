//! Strict audit of the RU/EN explanation catalog and the 96 theory cards.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::rules::RuleRegistry;
use math_core::{parse_protocol, to_expr};
use math_steps::{Catalog, Locale, TheoryCatalog, audit_theory_cards};
use serde_json::{Map, Value};
const EXPLANATIONS: &str = include_str!("../data/explanations.json");
const CARDS: &str = include_str!("../data/theory_cards.json");
type Entries = Map<String, Value>;
fn entries_from(raw: &str) -> Entries {
    match serde_json::from_str(raw).expect("valid JSON") {
        Value::Object(map) => map,
        _ => panic!("root must be an object"),
    }
}
fn entries() -> Entries {
    entries_from(EXPLANATIONS)
}
fn each(mut check: impl FnMut(&str, &Value)) {
    for (key, value) in entries() {
        check(&key, &value);
    }
}
fn template<'a>(value: &'a Value, locale: &str) -> &'a str {
    value["templates"][locale].as_str().expect("template")
}
fn arity(value: &Value) -> usize {
    value["arity"].as_u64().expect("arity") as usize
}
fn placeholders(text: &str) -> Vec<usize> {
    let mut found = Vec::new();
    for (index, _) in text.match_indices("ARG") {
        let digits = text[index + 3..]
            .chars()
            .take_while(char::is_ascii_digit)
            .collect::<String>();
        if let Ok(number) = digits.parse() {
            found.push(number);
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}
fn declared_keys(raw: &str) -> usize {
    raw.lines()
        .filter(|line| line.starts_with("  \"") && line.ends_with("\": {"))
        .count()
}
fn snake(camel: &str) -> String {
    let mut out = String::new();
    for (index, character) in camel.char_indices() {
        if character.is_uppercase() && index > 0 {
            out.push('_');
        }
        out.push(character.to_ascii_lowercase());
    }
    out.replace("l_hopital", "lhopital")
}
fn registry() -> RuleRegistry {
    RuleRegistry::builtin().expect("builtin registry")
}
fn slugs<T: std::fmt::Debug>(items: impl Iterator<Item = T>) -> Vec<String> {
    let mut out: Vec<String> = items.map(|item| snake(&format!("{item:?}"))).collect();
    out.sort();
    out.dedup();
    out
}
fn count_prefix(entries: &Entries, prefix: &str) -> usize {
    entries.keys().filter(|key| key.starts_with(prefix)).count()
}
#[test]
fn explanations_have_at_least_3020_keys() {
    assert!(entries().len() >= 3020, "{}", entries().len());
}
#[test]
fn explanations_have_no_duplicate_top_keys() {
    assert_eq!(declared_keys(EXPLANATIONS), entries().len());
}
#[test]
fn explanation_templates_are_nonempty() {
    each(|key, value| {
        for locale in ["default", "ru"] {
            assert!(!template(value, locale).trim().is_empty(), "{key}");
        }
        assert_ne!(template(value, "default"), template(value, "ru"), "{key}");
    });
}
#[test]
fn explanation_placeholders_match_arity() {
    each(|key, value| {
        let expected: Vec<usize> = (1..=arity(value)).collect();
        for locale in ["default", "ru"] {
            assert_eq!(placeholders(template(value, locale)), expected, "{key}");
        }
    });
}
#[test]
fn explanations_have_no_arg_zero() {
    each(|key, value| {
        for locale in ["default", "ru"] {
            assert!(!template(value, locale).contains("ARG0"), "{key}");
        }
    });
}
#[test]
fn explanations_keep_seed_keys() {
    let map = entries();
    let seeds = "add sub mul div pow sqrt_perfect frac_reduce frac_add_common kernel_normalize_expr method_arithmetic_standard method_ode_second_order err_out_of_scope err_parse_failure answer_ode trig_eval int_eval_bar system_cramer matrix_eigen_eval";
    for key in seeds.split(' ') {
        assert!(map.contains_key(key), "{key}");
    }
    let fraction = &map["frac_reduce"];
    assert_eq!(arity(fraction), 1);
    assert_eq!(arity(&map["rel_combine_linear_terms"]), 2);
    assert_eq!(template(fraction, "default"), "Reduce the fraction by ARG1");
    assert_eq!(template(fraction, "ru"), "Сократим дробь на ARG1");
}
#[test]
fn explanations_have_rule_companions() {
    let map = entries();
    for rule in registry().rules() {
        let id = rule.id();
        let topic = snake(&format!("{:?}", rule.spec().topic));
        for prefix in "why_summary why_when why_pitfall why_verify recover".split(' ') {
            assert!(map.contains_key(&format!("{prefix}_{id}")), "{id}");
        }
        assert!(map.contains_key(&format!("hint_{topic}_{id}_1")), "{id}");
    }
}
#[test]
fn explanations_have_why_variants() {
    assert!(count_prefix(&entries(), "why_") >= 1152);
}
#[test]
fn explanations_have_hints() {
    assert!(count_prefix(&entries(), "hint_") >= 384);
}
#[test]
fn explanations_have_topic_edges() {
    assert!(count_prefix(&entries(), "edge_") >= 104);
}
#[test]
fn explanations_have_concepts() {
    assert!(count_prefix(&entries(), "concept_") >= 100);
}
#[test]
fn explanations_have_error_hints() {
    assert!(count_prefix(&entries(), "err_hint_") >= 100);
}
#[test]
fn explanations_have_substeps() {
    let map = entries();
    let mut methods = slugs(
        registry()
            .rules()
            .iter()
            .flat_map(|rule| rule.spec().methods.clone()),
    );
    methods.push(String::from("inequality_transcendental"));
    methods.sort();
    methods.dedup();
    assert_eq!(methods.len(), 58);
    let stages = "setup transform solve check reduce conclude domain review";
    let missing: Vec<String> = methods
        .iter()
        .flat_map(|method| {
            stages
                .split(' ')
                .map(move |stage| format!("substep_{method}_{stage}"))
        })
        .filter(|key| !map.contains_key(key))
        .collect();
    assert!(missing.is_empty(), "{missing:?}");
}
#[test]
fn explanations_have_worked_stages() {
    let map = entries();
    let stages = "apply explain justify reflect compare summarize";
    for stage in stages.split(' ') {
        assert!(map.contains_key(&format!("worked_arithmetic_standard_{stage}")));
    }
}
#[test]
fn explanations_have_phases() {
    let map = entries();
    let phases = slugs(registry().rules().iter().map(|rule| rule.spec().phase));
    assert_eq!(phases.len(), 47);
    for phase in phases {
        assert!(map.contains_key(&format!("phase_{phase}")), "{phase}");
    }
}
#[test]
fn explanations_have_topic_diagnostics() {
    let map = entries();
    let topics = slugs(registry().rules().iter().map(|rule| rule.spec().topic));
    assert_eq!(topics.len(), 26);
    let cases = "not_applicable empty_domain extraneous_root budget verification unsupported";
    let missing: Vec<String> = topics
        .iter()
        .flat_map(|topic| {
            cases
                .split(' ')
                .map(move |case| format!("diag_{topic}_{case}"))
        })
        .filter(|key| !map.contains_key(key))
        .collect();
    assert!(missing.is_empty(), "{missing:?}");
}
#[test]
fn explanations_render_without_placeholder_leak() {
    let catalog = Catalog::embedded().expect("catalog");
    let prefixes = "why_ hint_ substep_ worked_ diag_ concept_ err_hint_";
    for key in entries()
        .keys()
        .filter(|key| prefixes.split(' ').any(|p| key.starts_with(p)))
    {
        for locale in [Locale::En, Locale::Ru] {
            let text = catalog.render(key, &[], locale).expect(key);
            assert!(!text.contains("ARG"), "{key}");
        }
    }
}
#[test]
fn theory_catalog_has_96_cards() {
    assert_eq!(TheoryCatalog::builtin().len(), 96);
}
#[test]
fn theory_audit_complete_is_empty() {
    let errors = audit_theory_cards(TheoryCatalog::builtin(), true);
    assert!(errors.is_empty(), "{errors:?}");
}
#[test]
fn theory_cards_cover_every_rule() {
    let catalog = TheoryCatalog::builtin();
    for rule in registry().rules() {
        assert!(catalog.get(rule.id()).is_some(), "{}", rule.id());
    }
}
#[test]
fn theory_formulas_match_arity() {
    let map = entries();
    for (id, card) in TheoryCatalog::builtin().iter() {
        let key = registry().get(id).expect(id).spec().explain_key.clone();
        let expected: Vec<usize> = (1..=arity(&map[&key])).collect();
        assert_eq!(placeholders(&card.formula), expected, "{id}");
    }
}
#[test]
fn theory_formula_has_no_arg_zero() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert!(!card.formula.contains("ARG0"), "{id}");
    }
}
#[test]
fn theory_prose_is_nonempty_and_distinct() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert!(!card.text_en.trim().is_empty(), "{id}");
        assert!(!card.text_ru.trim().is_empty(), "{id}");
        assert_ne!(card.text_en, card.text_ru, "{id}");
    }
}
#[test]
fn theory_prose_has_no_placeholders() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert!(!card.text_en.contains("ARG"), "{id}");
        assert!(!card.text_ru.contains("ARG"), "{id}");
    }
}
#[test]
fn theory_examples_parse() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        let before = parse_protocol(&card.example_before).expect(id);
        let after = parse_protocol(&card.example_after).expect(id);
        assert!(to_expr(&before).is_ok(), "{id}");
        assert!(to_expr(&after).is_ok(), "{id}");
        assert!(card.example_before.starts_with('{'), "{id}");
    }
}
#[test]
fn catalog_resolves_every_theory_card() {
    let catalog = Catalog::embedded().expect("catalog");
    for rule in registry().rules() {
        assert!(catalog.theory_card(rule.id()).is_some(), "{}", rule.id());
    }
}
#[test]
fn catalog_key_count_matches_declared() {
    assert_eq!(declared_keys(EXPLANATIONS), entries().len());
    assert_eq!(declared_keys(CARDS), entries_from(CARDS).len());
}
#[test]
fn explanations_have_phase_domain_keys() {
    let map = entries();
    for key in "phase_reduce_fractions phase_eval_exact_arith phase_split_at_zeros".split(' ') {
        assert!(map.contains_key(key), "{key}");
    }
}
#[test]
fn theory_cards_have_known_formulas() {
    let catalog = TheoryCatalog::builtin();
    assert_eq!(catalog.get("add_int").expect("card").formula, "a + 0 = a");
    assert!(
        catalog
            .get("quad_formula_two_real")
            .expect("card")
            .formula
            .contains("sqrt")
    );
}
#[test]
fn seed_rule_explain_parity() {
    let map = entries();
    for rule in registry().rules() {
        let key = rule.spec().explain_key.as_str();
        assert_eq!(arity(&map[key]), rule.spec().explain_args.len(), "{key}");
    }
}
