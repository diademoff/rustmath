//! Audit of the embedded RU/EN catalog and end-to-end didactic rendering.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::{
    Expr, MethodId, Opts, ParseError, RuleId, Solution, SymbolId, Unsupported, VerifyFailure,
    parse_protocol, rules::RuleRegistry, solve, to_expr,
};
use math_steps::{Catalog, Locale, render_solution, render_unsupported};
type Map = serde_json::Map<String, serde_json::Value>;
#[rustfmt::skip]
const KERNEL_KEYS: &str = "kernel_normalize_expr kernel_eval_exact_arith kernel_reduce_fractions kernel_final_canonical kernel_normalize_sides kernel_normalize_standard_form kernel_factor_quadratic kernel_divide_leading_coeff kernel_move_vars_left kernel_move_consts_right kernel_combine_like_terms kernel_identify_coeffs kernel_compute_discriminant kernel_apply_quadratic_formula kernel_simplify_radicals kernel_zero_product_split kernel_solve_linear_factors kernel_verify_answer kernel_collect_domain kernel_combine_fractions kernel_factor_polynomial kernel_clear_denominators kernel_isolate_radical kernel_raise_both_sides kernel_isolate_abs kernel_split_cases kernel_align_exp_base kernel_substitute_exponential kernel_apply_log_rules kernel_apply_injective kernel_build_sign_chart kernel_filter_domain_roots kernel_analyze_parameters kernel_eliminate_variable kernel_compute_determinants kernel_invert_matrix kernel_back_substitute";
#[rustfmt::skip]
const KEYS: &str = concat!(
    "method_arithmetic_standard method_linear_standard method_quadratic_formula ",
    "method_quadratic_factoring err_out_of_scope err_needs_assumption err_step_limit err_verification_failed err_parse_failure ",
    "method_poly_standard method_poly_factoring method_rational_standard method_powers_logs_standard method_higher_poly_rational_roots method_rational_eq_standard ",
    "method_radical_eq_isolate_square method_exponential_eq_standard method_logarithmic_eq_standard method_absolute_eq_split method_parametric_standard method_inequality_linear ",
    "method_inequality_sign_chart method_inequality_abs_split method_inequality_transcendental method_inequality_parametric method_system_gaussian method_system_substitution ",
    "method_system_elimination method_system_cramer method_system_matrix_inverse method_system_parametric",);
fn entries() -> Map {
    let value: serde_json::Value =
        serde_json::from_str(include_str!("../data/explanations.json")).expect("valid catalog");
    match value {
        serde_json::Value::Object(map) => map,
        _ => panic!("catalog root must be an object"),
    }
}
fn entry<'a>(map: &'a Map, key: &str) -> &'a serde_json::Value {
    map.get(key)
        .unwrap_or_else(|| panic!("missing catalog key {key}"))
}
fn template<'a>(value: &'a serde_json::Value, locale: &str) -> &'a str {
    value
        .get("templates")
        .and_then(|templates| templates.get(locale))
        .and_then(serde_json::Value::as_str)
        .expect("template string")
}
fn arity(value: &serde_json::Value) -> usize {
    value
        .get("arity")
        .and_then(serde_json::Value::as_u64)
        .expect("arity") as usize
}
fn placeholders(text: &str) -> Vec<usize> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut index = 0;
    while index + 3 <= bytes.len() {
        if &bytes[index..index + 3] == b"ARG" {
            let start = index + 3;
            let mut end = start;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end > start {
                found.push(text[start..end].parse().expect("placeholder number"));
            }
            index = end;
        } else {
            index += 1;
        }
    }
    found
}
#[rustfmt::skip]
fn expr(input: &str) -> Expr { to_expr(&parse_protocol(input).unwrap()).unwrap() }
#[rustfmt::skip]
fn sol(input: &str) -> Solution { solve(&expr(input), &Opts::new()).unwrap() }
fn rendered(input: &str, locale: Locale) -> math_steps::DidacticSolution {
    render_solution(&sol(input), locale).unwrap()
}
fn registry() -> RuleRegistry {
    RuleRegistry::builtin().unwrap()
}
#[test]
fn catalog_parses() {
    assert!(entries().len() >= 52);
}
#[test]
fn catalog_entries_have_both_templates() {
    for (key, value) in entries() {
        assert!(!template(&value, "default").trim().is_empty(), "{key}");
        assert!(!template(&value, "ru").trim().is_empty(), "{key}");
    }
}
#[test]
fn every_catalog_entry_has_valid_arity() {
    for (key, value) in entries() {
        assert!(arity(&value) <= 9, "{key}");
    }
}
#[test]
fn every_rule_explain_key_exists() {
    let map = entries();
    for rule in registry().rules() {
        assert!(
            map.contains_key(&rule.spec().explain_key),
            "rule {}",
            rule.id()
        );
    }
}
#[test]
fn every_rule_arity_matches() {
    let map = entries();
    for rule in registry().rules() {
        assert_eq!(
            arity(entry(&map, &rule.spec().explain_key)),
            rule.spec().explain_args.len(),
            "rule {}",
            rule.id()
        );
    }
}
#[test]
fn rule_templates_respect_arity() {
    let map = entries();
    for rule in registry().rules() {
        let value = entry(&map, &rule.spec().explain_key);
        for locale in ["default", "ru"] {
            for placeholder in placeholders(template(value, locale)) {
                assert!(
                    placeholder >= 1 && placeholder <= arity(value),
                    "rule {}",
                    rule.id()
                );
            }
        }
    }
}
#[test]
fn every_catalog_template_respects_arity() {
    for (key, value) in entries() {
        for locale in ["default", "ru"] {
            for placeholder in placeholders(template(&value, locale)) {
                assert!(
                    placeholder >= 1 && placeholder <= arity(&value),
                    "{key}/{locale}"
                );
            }
        }
    }
}
#[test]
fn registry_has_all_builtin_rules() {
    assert!(registry().rules().len() >= 25);
}
#[test]
fn kernel_keys_are_present() {
    let map = entries();
    for key in KERNEL_KEYS.split(' ') {
        assert!(map.contains_key(key), "{key}");
    }
}
#[test]
fn method_and_error_keys_are_present() {
    let map = entries();
    for key in KEYS.split(' ') {
        assert!(map.contains_key(key), "{key}");
    }
}
#[test]
fn arithmetic_en() {
    let card = rendered("{frac({6},{8})}", Locale::En);
    assert_eq!(card.method_label, "Standard arithmetic");
    assert_eq!(card.method_id, MethodId::ArithmeticStandard);
    assert_eq!(card.answer, "3/4");
    assert!(card.verified && !card.steps.is_empty());
}
#[test]
fn arithmetic_ru() {
    let card = rendered("{frac({6},{8})}", Locale::Ru);
    assert_eq!(card.method_label, "Стандартная арифметика");
    assert!(card.steps.iter().all(|step| !step.text.contains("ARG")));
}
#[test]
fn arithmetic_steps_are_proved() {
    let card = rendered("{frac({6},{8})}", Locale::En);
    assert!(
        card.steps
            .iter()
            .all(|step| step.verified && !step.text.is_empty())
    );
}
#[test]
fn linear_en() {
    let card = rendered("{2x+3=7}", Locale::En);
    assert_eq!(card.method_label, "Standard linear method");
    assert_eq!(card.answer, "2");
    assert!(card.steps.len() >= 2);
}
#[test]
fn linear_ru() {
    let card = rendered("{2x+3=7}", Locale::Ru);
    assert_eq!(
        card.method_label,
        "Стандартный метод решения линейных уравнений"
    );
    assert!(card.steps.iter().all(|step| !step.text.contains("ARG")));
}
#[test]
fn linear_problem_domain_and_indexes() {
    let card = rendered("{3x-1=2x+4}", Locale::En);
    assert!(card.problem.starts_with("3*x"));
    assert!(card.domain.starts_with("real") && card.steps[0].text.contains("2*x"));
    for (index, step) in card.steps.iter().enumerate() {
        assert_eq!(step.index, index);
        assert!(!step.before.is_empty() && !step.after.is_empty());
    }
}
#[test]
fn quadratic_en() {
    let card = rendered("{x^2-5x+6=0}", Locale::En);
    assert_eq!(card.method_label, "Factoring");
    assert_eq!(card.method_id, MethodId::QuadraticFactoring);
    assert_eq!(card.answer, "2, 3");
}
#[test]
fn quadratic_ru() {
    let card = rendered("{x^2-5x+6=0}", Locale::Ru);
    assert_eq!(card.method_label, "Разложение на множители");
}
#[test]
fn quadratic_has_two_methods() {
    let card = rendered("{x^2-5x+6=0}", Locale::En);
    assert_eq!(card.alternatives.len(), 1);
    assert_eq!(card.alternatives[0].method_id, MethodId::QuadraticFormula);
    assert_eq!(card.alternatives[0].method_label, "Quadratic formula");
}
#[test]
fn quadratic_verified_flags() {
    let card = rendered("{x^2-5x+6=0}", Locale::En);
    assert!(card.verified);
    assert!(card.steps.iter().all(|step| step.verified));
    assert!(card.alternatives[0].steps.iter().all(|step| step.verified));
}
#[test]
fn no_solution_en() {
    assert_eq!(rendered("{x^2+1=0}", Locale::En).answer, "No real solution");
}
#[test]
fn no_solution_ru() {
    assert_eq!(
        rendered("{x^2+1=0}", Locale::Ru).answer,
        "Действительных корней нет"
    );
}
#[test]
fn identity_en() {
    assert_eq!(
        rendered("{0=0}", Locale::En).answer,
        "True for every value in the domain"
    );
}
#[test]
fn identity_ru() {
    assert_eq!(
        rendered("{0=0}", Locale::Ru).answer,
        "Верно при всех значениях из области определения"
    );
}
fn unsupported_cases() -> Vec<Unsupported> {
    vec![
        Unsupported::OutOfScope("test"),
        Unsupported::NeedsAssumption {
            reason: "multiple_variables",
            symbols: vec![SymbolId::new("x"), SymbolId::new("y")],
        },
        Unsupported::StepLimitExceeded {
            method: MethodId::LinearStandard,
            limit: 1,
        },
        Unsupported::VerificationFailed {
            rule: RuleId::new("add_int"),
            failure: VerifyFailure::NonZeroResidual,
        },
        Unsupported::ParseFailure(ParseError::new("bad_input", 0, "test")),
    ]
}
#[test]
fn unsupported_en_all_variants() {
    let expected = [
        "This problem is outside the supported scope",
        "Additional assumptions are required",
        "The step limit was reached",
        "The result could not be verified",
        "The input could not be parsed",
    ];
    for (error, text) in unsupported_cases().iter().zip(expected) {
        assert_eq!(render_unsupported(error, Locale::En), text);
    }
}
#[test]
fn unsupported_ru_all_variants() {
    let expected = [
        "Эта задача выходит за рамки поддерживаемых",
        "Требуются дополнительные предположения",
        "Достигнут предел числа шагов",
        "Не удалось проверить результат",
        "Не удалось разобрать ввод",
    ];
    for (error, text) in unsupported_cases().iter().zip(expected) {
        assert_eq!(render_unsupported(error, Locale::Ru), text);
    }
}
#[test]
fn frac_reduce_substitutes_one_argument_en() {
    let text = Catalog::embedded()
        .unwrap()
        .render("frac_reduce", &[Expr::int(6)], Locale::En)
        .unwrap();
    assert_eq!(text, "Reduce the fraction by 6");
}
#[test]
fn frac_reduce_substitutes_one_argument_ru() {
    let text = Catalog::embedded()
        .unwrap()
        .render("frac_reduce", &[Expr::int(6)], Locale::Ru)
        .unwrap();
    assert_eq!(text, "Сократим дробь на 6");
}
#[test]
fn substitution_leaves_no_tokens_when_arity_is_satisfied() {
    let catalog = Catalog::embedded().unwrap();
    let cases = [
        ("frac_reduce", vec![Expr::sym("x")]),
        ("frac_add_common", vec![Expr::int(6)]),
        ("rel_expand_parens", vec![Expr::int(2)]),
        ("rel_move_left_var_eq", vec![Expr::sym("x")]),
        ("rel_move_right_const_eq", vec![Expr::int(3)]),
        (
            "rel_combine_linear_terms",
            vec![Expr::sym("x"), Expr::int(2)],
        ),
        ("rel_divide_leading_coeff", vec![Expr::int(4)]),
        ("rel_linear_no_solution", vec![Expr::int(0), Expr::int(5)]),
    ];
    for (key, args) in cases {
        for locale in [Locale::En, Locale::Ru] {
            let text = catalog.render(key, &args, locale).unwrap();
            assert!(!text.contains("ARG"), "{key}: {text}");
        }
    }
}
#[test]
fn catalog_rejects_unknown_keys() {
    let catalog = Catalog::embedded().unwrap();
    assert!(catalog.render("does_not_exist", &[], Locale::En).is_err());
}
