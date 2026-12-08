//! M4-05 coverage: rule DSL extensions, the 24 M4 YAML rules and `builtin()`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, FuncKind, MethodId, PhaseId, TopicId};
use math_core::rules::{
    KNOWN_KERNELS, Pattern, RuleError, RuleRegistry, RuleSpec, match_pattern, validate_rule,
};
use math_core::{parse_protocol, to_expr};

const M4_IDS: &[&str] = &[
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
    "matrix_lu_decomp",
    "matrix_qr_decomp",
    "matrix_nullspace",
    "matrix_colspace",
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
    "ode_cauchy_euler",
    "ode_higher_order",
    "ode_system_2x2",
    "laplace_direct",
    "laplace_inverse",
];

fn registry() -> RuleRegistry {
    RuleRegistry::builtin().unwrap()
}

fn spec_of(id: &str) -> RuleSpec {
    registry().get(id).unwrap().spec().clone()
}

fn proto(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn payload<'a>(
    rules: &'a RuleRegistry,
    id: &str,
) -> (
    Option<bool>,
    Option<&'a str>,
    Option<&'a str>,
    Option<&'a str>,
) {
    let obligation = &rules.get(id).unwrap().spec().obligation;
    (
        obligation.check_polar,
        obligation.matrix_kind.as_deref(),
        obligation.series_kind.as_deref(),
        obligation.ode_form.as_deref(),
    )
}

#[test]
fn builtin_registry_holds_all_m1_to_m4_rules() {
    assert_eq!(registry().rules().len(), 100 + M4_IDS.len());
}

#[test]
fn all_29_m4_rule_ids_are_present() {
    let rules = registry();
    for id in M4_IDS {
        assert!(rules.get(id).is_some(), "missing rule {id}");
    }
}

#[test]
fn every_m4_rule_is_kernel_backed() {
    let rules = registry();
    for id in M4_IDS {
        let rule = rules.get(id).unwrap();
        assert!(rule.is_kernel(), "{id}");
        assert!(rule.pattern().is_none(), "{id}");
        let kernel = rule.spec().kernel.clone().unwrap();
        assert!(KNOWN_KERNELS.contains(&kernel.as_str()), "{id}");
    }
}

#[test]
fn every_m4_rule_has_a_full_test_matrix() {
    let rules = registry();
    for id in M4_IDS {
        let tests = &rules.get(id).unwrap().spec().tests;
        assert!(!tests.positive.is_empty(), "{id}");
        assert!(!tests.negative.is_empty(), "{id}");
        assert!(!tests.domain_boundary.is_empty(), "{id}");
    }
}

#[test]
fn every_m4_rule_matrix_entry_parses() {
    let rules = registry();
    for id in M4_IDS {
        let tests = &rules.get(id).unwrap().spec().tests;
        for case in &tests.positive {
            proto(&case.input);
            proto(&case.expected_after);
        }
        for case in &tests.negative {
            proto(&case.input);
        }
        for case in &tests.domain_boundary {
            proto(&case.input);
        }
    }
}

#[test]
fn m4_topics_are_covered() {
    let rules = registry();
    for (topic, expected) in [
        (TopicId::ComplexNumbers, 3),
        (TopicId::Combinatorics, 3),
        (TopicId::MatricesVectors, 10),
        (TopicId::Series, 3),
        (TopicId::ConicSections, 1),
        (TopicId::FunctionProperties, 1),
        (TopicId::DiffEquations, 12),
    ] {
        let count = rules
            .rules()
            .iter()
            .filter(|rule| rule.spec().topic == topic)
            .count();
        assert_eq!(count, expected, "{topic:?}");
    }
}

#[test]
fn all_18_m4_methods_appear_in_rules() {
    let rules = registry();
    for method in [
        MethodId::ComplexArith,
        MethodId::ComplexPolar,
        MethodId::ComplexPolyRoots,
        MethodId::CombinatoricsEval,
        MethodId::BinomialExpansion,
        MethodId::MatrixArith,
        MethodId::MatrixDet,
        MethodId::MatrixInverse,
        MethodId::MatrixRank,
        MethodId::MatrixEigen,
        MethodId::VectorOps,
        MethodId::SumFinite,
        MethodId::SeriesConvergence,
        MethodId::SeriesRadius,
        MethodId::ConicClassify,
        MethodId::FunctionAnalyze,
        MethodId::OdeFirstOrder,
        MethodId::OdeSecondOrder,
    ] {
        assert!(
            rules
                .rules()
                .iter()
                .any(|rule| rule.spec().methods.contains(&method)),
            "missing method {method:?}"
        );
    }
}

#[test]
fn all_15_m4_phases_appear_in_rules() {
    let rules = registry();
    for phase in [
        PhaseId::ComplexNormalize,
        PhaseId::ComplexToPolar,
        PhaseId::CombEvaluate,
        PhaseId::BinomialExpand,
        PhaseId::MatrixReduce,
        PhaseId::MatrixCharPoly,
        PhaseId::MatrixNullspace,
        PhaseId::VectorCompute,
        PhaseId::SumClosedForm,
        PhaseId::SeriesTestConvergence,
        PhaseId::SeriesFindRadius,
        PhaseId::ConicCompleteSquare,
        PhaseId::FuncStudyProperty,
        PhaseId::OdeSolveGeneral,
        PhaseId::OdeApplyIvp,
    ] {
        assert!(
            rules.rules().iter().any(|rule| rule.spec().phase == phase),
            "{phase:?}"
        );
    }
}

#[test]
fn m4_explain_keys_are_unique_and_argless() {
    let rules = registry();
    let mut keys = Vec::with_capacity(M4_IDS.len());
    for id in M4_IDS {
        let rule = rules.get(id).unwrap();
        assert!(rule.spec().explain_args.is_empty(), "{id}");
        keys.push(rule.spec().explain_key.clone());
    }
    keys.sort();
    keys.dedup();
    assert_eq!(keys.len(), M4_IDS.len());
}

#[test]
fn m4_typed_obligation_payloads_match() {
    const CONVERGENCE: &str = "convergence_test";
    const RADIUS: &str = "power_radius_and_interval";
    let rules = registry();
    for (id, polar, matrix, series, ode) in [
        ("complex_arith_eval", Some(false), None, None, None),
        ("complex_polar_form", Some(true), None, None, None),
        ("complex_poly_roots", None, None, None, None),
        ("comb_factorial_eval", None, None, None, None),
        ("comb_choose_perm_eval", None, None, None, None),
        ("comb_binomial_expand", None, None, None, None),
        ("matrix_arith_eval", None, Some("arithmetic"), None, None),
        ("matrix_det_eval", None, Some("determinant"), None, None),
        ("matrix_inverse_eval", None, Some("inverse"), None, None),
        ("matrix_rank_eval", None, Some("rank"), None, None),
        ("matrix_eigen_eval", None, Some("eigen"), None, None),
        ("vector_ops_eval", None, Some("vector_dot"), None, None),
        ("sum_finite_eval", None, None, Some("finite_direct"), None),
        (
            "series_convergence_test",
            None,
            None,
            Some(CONVERGENCE),
            None,
        ),
        ("series_power_radius", None, None, Some(RADIUS), None),
        ("conic_classify_canonical", None, None, None, None),
        ("func_analyze_properties", None, None, None, None),
        ("ode_first_separable", None, None, None, Some("explicit")),
        ("ode_first_linear", None, None, None, Some("explicit")),
        ("ode_first_bernoulli", None, None, None, Some("explicit")),
        ("ode_first_homogeneous", None, None, None, Some("explicit")),
        ("ode_first_exact", None, None, None, Some("implicit")),
        ("ode_second_const_coeff", None, None, None, Some("explicit")),
        ("ode_apply_ivp", None, None, None, Some("particular")),
    ] {
        assert_eq!(payload(&rules, id), (polar, matrix, series, ode), "{id}");
    }
}

fn assert_invalid(spec: RuleSpec) {
    assert!(matches!(
        validate_rule(&spec),
        Err(RuleError::InvalidObligation(_))
    ));
}

#[test]
fn missing_or_misplaced_typed_fields_are_rejected() {
    let mut missing_polar = spec_of("complex_arith_eval");
    missing_polar.obligation.check_polar = None;
    assert_invalid(missing_polar);
    let mut misplaced = spec_of("complex_poly_roots");
    misplaced.obligation.matrix_kind = Some("determinant".to_string());
    assert_invalid(misplaced);
}

#[test]
fn matrix_check_requires_a_known_kind() {
    let mut missing = spec_of("matrix_det_eval");
    missing.obligation.matrix_kind = None;
    assert_invalid(missing);
    let mut bogus = spec_of("matrix_det_eval");
    bogus.obligation.matrix_kind = Some("adjugate".to_string());
    assert_invalid(bogus);
}

#[test]
fn series_check_requires_a_known_kind() {
    let mut missing = spec_of("series_power_radius");
    missing.obligation.series_kind = None;
    assert_invalid(missing);
    let mut bogus = spec_of("sum_finite_eval");
    bogus.obligation.series_kind = Some("harmonic".to_string());
    assert_invalid(bogus);
}

#[test]
fn ode_check_requires_a_known_form() {
    let mut missing = spec_of("ode_apply_ivp");
    missing.obligation.ode_form = None;
    assert_invalid(missing);
    let mut bogus = spec_of("ode_first_exact");
    bogus.obligation.ode_form = Some("separable".to_string());
    assert_invalid(bogus);
}

fn probe_yaml(topic: &str, phase: &str) -> String {
    format!(
        "id: m4_probe\nversion: 1\ntopic: {topic}\nphase: {phase}\nmethods: [complex_arith]\npriority: 100\nkernel: complex_arith_eval\nobligation: {{ kind: complex_identity, check_polar: false }}\nexplain_key: complex_arith_eval\ntests:\n\x20\x20positive:\n\x20\x20- {{ input: \"{{x}}\", expected_after: \"{{x}}\" }}\n\x20\x20negative:\n\x20\x20- {{ input: \"{{y}}\", reason: \"other\" }}\n\x20\x20domain_boundary:\n\x20\x20- {{ input: \"{{z}}\", expected_applicable: true, reason: \"edge\" }}\n"
    )
}

#[test]
fn unknown_m4_topic_and_phase_are_rejected_by_serde() {
    assert!(matches!(
        RuleSpec::from_yaml(&probe_yaml("complex_typo", "complex_normalize")),
        Err(RuleError::Yaml(_))
    ));
    assert!(matches!(
        RuleSpec::from_yaml(&probe_yaml("complex_numbers", "complex_typo")),
        Err(RuleError::Yaml(_))
    ));
    assert!(RuleSpec::from_yaml(&probe_yaml("complex_numbers", "complex_normalize")).is_ok());
}

#[test]
fn m4_pattern_functions_cover_exact_arities() {
    for (text, kind, arity) in [
        ("factorial($a)", FuncKind::Factorial, 1),
        ("choose($a, $b)", FuncKind::Choose, 2),
        ("perm($a, $b)", FuncKind::Perm, 2),
        ("re($a)", FuncKind::Re, 1),
        ("im($a)", FuncKind::Im, 1),
        ("conj($a)", FuncKind::Conj, 1),
        ("arg($a)", FuncKind::Arg, 1),
    ] {
        let pattern = Pattern::parse(text).unwrap();
        let expr = Expr::func(kind, (0..arity).map(|_| Expr::sym("x")).collect());
        assert_eq!(match_pattern(&pattern, &expr, None).len(), 1, "{text}");
    }
    for text in [
        "factorial($a, $b)",
        "choose($a)",
        "perm($a)",
        "re($a, $b)",
        "im($a, $b)",
    ] {
        assert!(Pattern::parse(text).is_err(), "{text}");
    }
}
