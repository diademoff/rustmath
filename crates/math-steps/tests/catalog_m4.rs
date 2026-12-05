//! M4-05 coverage: RU/EN catalog keys for the 24 M4 rules, phases and answers.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::rules::RuleRegistry;
use math_steps::{Catalog, Locale};

type Map = serde_json::Map<String, serde_json::Value>;

const M4_RULE_KEYS: &[&str] = &[
    "complex_arith_eval",
    "complex_polar_form",
    "complex_poly_roots",
    "comb_factorial_eval",
    "comb_choose_perm_eval",
    "comb_binomial_expand",
    "matrix_arith_eval",
    "matrix_det_eval",
    "matrix_inverse_eval",
    "matrix_rank_eval",
    "matrix_eigen_eval",
    "vector_ops_eval",
    "sum_finite_eval",
    "series_convergence_test",
    "series_power_radius",
    "conic_classify_canonical",
    "func_analyze_properties",
    "ode_first_separable",
    "ode_first_linear",
    "ode_first_bernoulli",
    "ode_first_homogeneous",
    "ode_first_exact",
    "ode_second_const_coeff",
    "ode_apply_ivp",
];

const M4_PHASE_KEYS: &[&str] = &[
    "kernel_complex_normalize",
    "kernel_complex_to_polar",
    "kernel_comb_evaluate",
    "kernel_binomial_expand",
    "kernel_matrix_reduce",
    "kernel_matrix_char_poly",
    "kernel_matrix_nullspace",
    "kernel_vector_compute",
    "kernel_sum_closed_form",
    "kernel_series_test_convergence",
    "kernel_series_find_radius",
    "kernel_conic_complete_square",
    "kernel_func_study_property",
    "kernel_ode_solve_general",
    "kernel_ode_apply_ivp",
];

const M4_ANSWER_KEYS: &[&str] = &[
    "answer_complex",
    "answer_series",
    "answer_eigen",
    "answer_conic",
    "answer_function_analysis",
    "answer_ode",
];

fn entries() -> Map {
    let value: serde_json::Value =
        serde_json::from_str(include_str!("../data/explanations.json")).expect("valid catalog");
    match value {
        serde_json::Value::Object(map) => map,
        _ => panic!("catalog root must be an object"),
    }
}

fn templates(map: &Map, key: &str) -> (String, String) {
    let entry = map
        .get(key)
        .unwrap_or_else(|| panic!("missing catalog key {key}"));
    let pick = |locale: &str| {
        entry
            .get("templates")
            .and_then(|templates| templates.get(locale))
            .and_then(serde_json::Value::as_str)
            .unwrap_or_else(|| panic!("missing {locale} template for {key}"))
            .to_owned()
    };
    (pick("default"), pick("ru"))
}

fn arity(map: &Map, key: &str) -> u64 {
    map.get(key)
        .and_then(|entry| entry.get("arity"))
        .and_then(serde_json::Value::as_u64)
        .unwrap_or_else(|| panic!("missing arity for {key}"))
}

#[test]
fn every_m4_rule_explain_key_is_present() {
    let map = entries();
    let registry = RuleRegistry::builtin().unwrap();
    for key in M4_RULE_KEYS {
        assert!(map.contains_key(*key), "{key}");
        assert!(registry.get(key).is_some(), "{key}");
    }
}

#[test]
fn every_m4_phase_key_is_present() {
    let map = entries();
    for key in M4_PHASE_KEYS {
        assert!(map.contains_key(*key), "{key}");
    }
}

#[test]
fn every_m4_answer_key_is_present() {
    let map = entries();
    for key in M4_ANSWER_KEYS {
        assert!(map.contains_key(*key), "{key}");
    }
}

#[test]
fn m4_rule_templates_are_nonempty_in_both_locales() {
    let map = entries();
    for key in M4_RULE_KEYS {
        let (en, ru) = templates(&map, key);
        assert!(!en.trim().is_empty(), "{key}");
        assert!(!ru.trim().is_empty(), "{key}");
        assert_ne!(en, ru, "{key}");
    }
}

#[test]
fn m4_phase_templates_are_nonempty_in_both_locales() {
    let map = entries();
    for key in M4_PHASE_KEYS {
        let (en, ru) = templates(&map, key);
        assert!(!en.trim().is_empty(), "{key}");
        assert!(!ru.trim().is_empty(), "{key}");
        assert_ne!(en, ru, "{key}");
    }
}

#[test]
fn m4_answer_templates_are_nonempty_in_both_locales() {
    let map = entries();
    for key in M4_ANSWER_KEYS {
        let (en, ru) = templates(&map, key);
        assert!(!en.trim().is_empty(), "{key}");
        assert!(!ru.trim().is_empty(), "{key}");
        assert_ne!(en, ru, "{key}");
    }
}

#[test]
fn m4_catalog_arities_match_rule_args() {
    let map = entries();
    let registry = RuleRegistry::builtin().unwrap();
    for key in M4_RULE_KEYS {
        let rule = registry.get(key).unwrap();
        assert_eq!(
            arity(&map, key),
            rule.spec().explain_args.len() as u64,
            "{key}"
        );
    }
}

#[test]
fn m4_templates_carry_zero_placeholders() {
    let map = entries();
    for key in M4_RULE_KEYS
        .iter()
        .chain(M4_PHASE_KEYS.iter())
        .chain(M4_ANSWER_KEYS.iter())
    {
        assert_eq!(arity(&map, key), 0, "{key}");
        let (en, ru) = templates(&map, key);
        assert!(!en.contains("ARG"), "{key}");
        assert!(!ru.contains("ARG"), "{key}");
    }
}

#[test]
fn m4_answer_labels_render_without_tokens() {
    let catalog = Catalog::embedded().unwrap();
    for key in M4_ANSWER_KEYS {
        for locale in [Locale::En, Locale::Ru] {
            let text = catalog.render(key, &[], locale).unwrap();
            assert!(!text.trim().is_empty(), "{key}");
            assert!(!text.contains("ARG"), "{key}");
        }
    }
}

#[test]
fn m4_method_labels_render_in_both_locales() {
    let catalog = Catalog::embedded().unwrap();
    for key in [
        "method_complex_arith",
        "method_complex_polar",
        "method_complex_poly_roots",
        "method_combinatorics_eval",
        "method_binomial_expansion",
        "method_matrix_arith",
        "method_matrix_det",
        "method_matrix_inverse",
        "method_matrix_rank",
        "method_matrix_eigen",
        "method_vector_ops",
        "method_sum_finite",
        "method_series_convergence",
        "method_series_radius",
        "method_conic_classify",
        "method_function_analyze",
        "method_ode_first_order",
        "method_ode_second_order",
    ] {
        for locale in [Locale::En, Locale::Ru] {
            let text = catalog.render(key, &[], locale).unwrap();
            assert!(!text.trim().is_empty(), "{key}");
        }
    }
}
