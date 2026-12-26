//! Strict audit of the RU/EN explanation catalog and the 101 theory cards.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::rules::RuleRegistry;
use math_core::{Expr, SymbolId, parse_protocol, to_expr};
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

fn registry() -> RuleRegistry {
    RuleRegistry::builtin().expect("builtin registry")
}

#[test]
fn explanations_have_no_duplicate_top_keys() {
    assert_eq!(declared_keys(EXPLANATIONS), entries().len());
}

#[test]
fn explanations_are_compact() {
    assert!(entries().len() <= 468, "{}", entries().len());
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
fn explanations_have_live_rule_keys() {
    let map = entries();
    for rule in registry().rules() {
        let spec = rule.spec();
        assert!(map.contains_key(spec.explain_key.as_str()), "{}", spec.id);
        for method in &spec.methods {
            let key = format!("method_{}", method.as_str());
            assert!(map.contains_key(&key), "{key}");
        }
    }
    let kernels = map.keys().filter(|key| key.starts_with("kernel_")).count();
    assert!(kernels >= 60, "{kernels}");
    for key in [
        "kernel_normalize_expr",
        "kernel_align_exp_base",
        "kernel_build_sign_chart",
        "err_out_of_scope",
        "err_needs_assumption",
        "err_step_limit",
        "err_verification_failed",
        "err_parse_failure",
        "err_area_requires_definite_integral",
        "answer_ode",
        "answer_conic",
        "answer_eigen",
        "answer_function_analysis",
        "answer_complex",
        "answer_series",
    ] {
        assert!(map.contains_key(key), "{key}");
    }
}

#[test]
fn explanations_render_without_placeholder_leak() {
    let catalog = Catalog::embedded().expect("catalog");
    for (key, value) in entries() {
        let args: Vec<Expr> = (0..arity(&value))
            .map(|index| Expr::Symbol(SymbolId::new(format!("v{index}"))))
            .collect();
        for locale in [Locale::En, Locale::Ru] {
            let text = catalog.render(&key, &args, locale).expect(&key);
            assert!(!text.contains("ARG"), "{key}");
        }
    }
}

#[test]
fn theory_catalog_has_all_cards() {
    let kernels = include_str!("../data/theory_cards_kernels.json");
    let base = TheoryCatalog::from_json_sources(&[CARDS, kernels]).expect("base cards");
    let school = TheoryCatalog::from_json_sources(&[
        include_str!("../data/school/theory_cards.json"),
        include_str!("../data/school_trig/theory_cards.json"),
        include_str!("../data/school_systems/theory_cards.json"),
        include_str!("../data/school_exact/theory_cards.json"),
        include_str!("../data/school_parameters/theory_cards.json"),
    ])
    .expect("school cards must parse without duplicate IDs");
    let builtin = TheoryCatalog::builtin();
    assert_eq!(school.len(), 76);
    assert_eq!(
        school
            .iter()
            .filter(|(id, _)| base.get(id).is_some())
            .count(),
        57
    );
    for (id, card) in base.iter() {
        assert_eq!(
            builtin.get(id),
            Some(school.get(id).unwrap_or(card)),
            "{id}"
        );
    }
    for (id, card) in school.iter() {
        assert_eq!(builtin.get(id), Some(card), "{id}");
    }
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
fn theory_cards_have_no_degenerate_examples() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert_ne!(card.example_before, card.example_after, "{id}");
        assert_ne!(
            card.example_before_display, card.example_after_display,
            "{id}"
        );
    }
}

#[test]
fn theory_cards_have_generic_formulas() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert!(!card.formula.contains("ARG"), "{id}");
        assert!(!card.text_en.contains("ARG"), "{id}");
        assert!(!card.text_ru.contains("ARG"), "{id}");
    }
}

#[test]
fn theory_cards_have_structured_examples() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert!(!card.formula_spans_en.is_empty(), "{id}");
        assert!(!card.formula_spans_ru.is_empty(), "{id}");
        assert!(card.example_before_display.is_some(), "{id}");
        assert!(!card.example_after_spans_en.is_empty(), "{id}");
        assert!(!card.example_after_spans_ru.is_empty(), "{id}");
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
fn theory_examples_parse() {
    for (id, card) in TheoryCatalog::builtin().iter() {
        let before = parse_protocol(&card.example_before).expect(id);
        assert!(to_expr(&before).is_ok(), "{id}");
        if card.example_after_display.is_some() {
            let after = parse_protocol(&card.example_after).expect(id);
            assert!(to_expr(&after).is_ok(), "{id}");
        } else {
            assert_ne!(card.example_after, card.example_before, "{id}");
        }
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
fn theory_cards_have_known_formulas() {
    let catalog = TheoryCatalog::builtin();
    assert_eq!(catalog.get("add_int").expect("card").formula, "a + 0 = a");
    let formula = &catalog.get("quad_formula_two_real").expect("card").formula;
    assert!(formula.contains("sqrt") || formula.contains('√'));
}

#[test]
fn seed_rule_explain_parity() {
    let map = entries();
    for rule in registry().rules() {
        let key = rule.spec().explain_key.as_str();
        assert_eq!(arity(&map[key]), rule.spec().explain_args.len(), "{key}");
    }
}

#[test]
fn theory_cards_use_tex_math_spans_without_ascii_leaks() {
    let forbidden = [
        "^", "!=", ">=", "<=", "sqrt(", "frac(", "det(", "lhs", "rhs",
    ];
    for (id, card) in TheoryCatalog::builtin().iter() {
        assert!(
            card.formula_spans_en
                .iter()
                .any(|s| matches!(s, math_steps::TextSpan::Math { .. })),
            "{id}: formula_spans_en lacks TeX math"
        );
        assert!(
            card.formula_spans_ru
                .iter()
                .any(|s| matches!(s, math_steps::TextSpan::Math { .. })),
            "{id}: formula_spans_ru lacks TeX math"
        );
        assert!(!card.text_spans_en.is_empty(), "{id}: empty text_spans_en");
        assert!(!card.text_spans_ru.is_empty(), "{id}: empty text_spans_ru");
        for span in card
            .formula_spans_en
            .iter()
            .chain(&card.formula_spans_ru)
            .chain(&card.text_spans_en)
            .chain(&card.text_spans_ru)
        {
            if let math_steps::TextSpan::Text { text } = span {
                for pat in forbidden {
                    assert!(
                        !text.contains(pat),
                        "{id}: plaintext '{pat}' leaked in span {text:?}"
                    );
                }
            }
        }
        assert!(
            !card.text_ru.contains("the common factor"),
            "{id}: English leak in RU text"
        );
    }
}
