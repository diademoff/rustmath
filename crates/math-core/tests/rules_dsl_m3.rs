//! M3 coverage for rule DSL topics, methods, phases, obligations, kernels and patterns.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, FuncKind, MethodId, PhaseId, TopicId};
use math_core::rules::{
    KNOWN_KERNELS, ObligationKind, Pattern, RuleError, RuleSpec, match_pattern, validate_rule,
};

const M3_KERNELS: &[&str] = &[
    "trig_evaluate",
    "deriv_solve",
    "deriv_higher_order",
    "limit_direct",
    "limit_algebraic",
    "limit_lhopital",
    "limit_taylor",
    "integrate_table",
    "integrate_substitution",
    "integrate_by_parts",
    "integrate_partial_fractions",
    "integrate_definite",
    "integrate_improper",
    "eval_bar_solve",
    "area_split_zeros",
];

fn base_yaml() -> String {
    concat!(
        "id: m3_kernel_rule\nversion: 1\ntopic: limits\nphase: limit_substitute\n",
        "methods: [limit_direct]\npriority: 100\nkernel: limit_direct\n",
        "obligation: { kind: limit_check }\nexplain_key: limit_direct\ntests:\n",
        "  positive:\n    - { input: \"{x}\", target: \"x\", expected_after: \"{x}\" }\n",
        "  negative:\n    - { input: \"{y}\", target: \"x\", reason: \"other variable\" }\n",
        "  domain_boundary:\n    - { input: \"{x}\", target: \"x\", expected_applicable: true, reason: \"total\" }\n",
    )
    .to_string()
}

fn spec_with(field: &str, value: &str) -> RuleSpec {
    RuleSpec::from_yaml(&base_yaml().replace(field, value)).unwrap()
}

fn obligation_spec(kind: &str) -> RuleSpec {
    spec_with(
        "obligation: { kind: limit_check }",
        &format!("obligation: {{ kind: {kind} }}"),
    )
}

fn binds(text: &str, kind: FuncKind) -> Expr {
    let expr = Expr::func(kind, vec![Expr::sym("x")]);
    let bindings = match_pattern(&Pattern::parse(text).unwrap(), &expr, None);
    assert_eq!(bindings.len(), 1, "{text}");
    bindings[0]["$a"].clone()
}

#[test]
fn m3_topics_deserialize() {
    for (name, id) in [
        ("trigonometry", TopicId::Trigonometry),
        ("limits", TopicId::Limits),
        ("derivatives", TopicId::Derivatives),
        ("integrals", TopicId::Integrals),
        ("area_under_curve", TopicId::AreaUnderCurve),
    ] {
        let spec = spec_with("topic: limits", &format!("topic: {name}"));
        assert_eq!(spec.topic, id);
        assert!(validate_rule(&spec).is_ok(), "{name}");
    }
}

#[test]
fn unknown_topic_is_rejected() {
    let yaml = base_yaml().replace("topic: limits", "topic: hypercalc");
    assert!(RuleSpec::from_yaml(&yaml).is_err());
}

#[test]
fn m3_methods_deserialize() {
    for (name, id) in [
        ("trig_standard", MethodId::TrigStandard),
        ("deriv_standard", MethodId::DerivStandard),
        ("deriv_higher_order", MethodId::DerivHigherOrder),
        ("limit_direct", MethodId::LimitDirect),
        ("limit_algebraic", MethodId::LimitAlgebraic),
        ("limit_lhopital", MethodId::LimitLHopital),
        ("limit_taylor", MethodId::LimitTaylor),
        ("integral_table", MethodId::IntegralTable),
        ("integral_substitution", MethodId::IntegralSubstitution),
        ("integral_by_parts", MethodId::IntegralByParts),
        (
            "integral_partial_fractions",
            MethodId::IntegralPartialFractions,
        ),
        ("integral_definite", MethodId::IntegralDefinite),
        ("integral_improper", MethodId::IntegralImproper),
        ("area_split_zeros", MethodId::AreaSplitZeros),
    ] {
        let spec = spec_with("methods: [limit_direct]", &format!("methods: [{name}]"));
        assert_eq!(spec.methods, vec![id]);
        assert!(validate_rule(&spec).is_ok(), "{name}");
    }
}

#[test]
fn unknown_method_is_rejected() {
    let yaml = base_yaml().replace("methods: [limit_direct]", "methods: [not_a_method]");
    assert!(RuleSpec::from_yaml(&yaml).is_err());
}

#[test]
fn all_methods_deserialize_via_yaml() {
    for &id in MethodId::ALL {
        let spec = spec_with(
            "methods: [limit_direct]",
            &format!("methods: [{}]", id.as_str()),
        );
        assert_eq!(spec.methods, vec![id]);
        assert!(validate_rule(&spec).is_ok(), "{}", id.as_str());
    }
}

#[test]
fn m3_phases_deserialize() {
    for (name, id) in [
        ("trig_evaluate", PhaseId::TrigEvaluate),
        ("differentiate_step", PhaseId::DifferentiateStep),
        ("limit_substitute", PhaseId::LimitSubstitute),
        ("limit_simplify", PhaseId::LimitSimplify),
        ("limit_apply_lhopital", PhaseId::LimitApplyLHopital),
        ("limit_expand_series", PhaseId::LimitExpandSeries),
        ("integrate_step", PhaseId::IntegrateStep),
        ("integrate_back_sub", PhaseId::IntegrateBackSub),
        ("integrate_eval_bounds", PhaseId::IntegrateEvalBounds),
        ("split_at_zeros", PhaseId::SplitAtZeros),
    ] {
        let spec = spec_with("phase: limit_substitute", &format!("phase: {name}"));
        assert_eq!(spec.phase, id);
        assert!(validate_rule(&spec).is_ok(), "{name}");
    }
}

#[test]
fn unknown_phase_is_rejected() {
    let yaml = base_yaml().replace("phase: limit_substitute", "phase: not_a_phase");
    assert!(RuleSpec::from_yaml(&yaml).is_err());
}

#[test]
fn m3_kernels_are_registered() {
    for kernel in M3_KERNELS {
        assert!(KNOWN_KERNELS.contains(kernel), "{kernel}");
    }
}

#[test]
fn every_m3_kernel_rule_validates() {
    for kernel in M3_KERNELS {
        let spec = spec_with("kernel: limit_direct", &format!("kernel: {kernel}"));
        assert!(validate_rule(&spec).is_ok(), "{kernel}");
    }
}

#[test]
fn unknown_kernel_is_rejected() {
    let spec = spec_with("kernel: limit_direct", "kernel: not_a_kernel");
    assert!(matches!(
        validate_rule(&spec),
        Err(RuleError::UnknownKernel { .. })
    ));
}

#[test]
fn obligation_derivative_check() {
    let spec = obligation_spec("derivative_check");
    assert_eq!(spec.obligation.kind, ObligationKind::DerivativeCheck);
    assert!(validate_rule(&spec).is_ok());
}

#[test]
fn obligation_antiderivative_check() {
    let spec = obligation_spec("antiderivative_check");
    assert_eq!(spec.obligation.kind, ObligationKind::AntiderivativeCheck);
    assert!(validate_rule(&spec).is_ok());
}

#[test]
fn obligation_limit_check() {
    let spec = obligation_spec("limit_check");
    assert_eq!(spec.obligation.kind, ObligationKind::LimitCheck);
    assert!(validate_rule(&spec).is_ok());
}

#[test]
fn obligation_definite_integral_check() {
    let spec = obligation_spec("definite_integral_check");
    assert_eq!(spec.obligation.kind, ObligationKind::DefiniteIntegralCheck);
    assert!(validate_rule(&spec).is_ok());
}

#[test]
fn obligation_area_check() {
    let spec = obligation_spec("area_check");
    assert_eq!(spec.obligation.kind, ObligationKind::AreaCheck);
    assert!(validate_rule(&spec).is_ok());
}

#[test]
fn pattern_sin_matches() {
    assert_eq!(binds("sin($a)", FuncKind::Sin), Expr::sym("x"));
}

#[test]
fn pattern_cos_matches() {
    assert_eq!(binds("cos($a)", FuncKind::Cos), Expr::sym("x"));
}

#[test]
fn pattern_tan_matches() {
    assert_eq!(binds("tan($a)", FuncKind::Tan), Expr::sym("x"));
}

#[test]
fn pattern_cot_matches() {
    assert_eq!(binds("cot($a)", FuncKind::Cot), Expr::sym("x"));
}

#[test]
fn pattern_sec_matches() {
    assert_eq!(binds("sec($a)", FuncKind::Sec), Expr::sym("x"));
}

#[test]
fn pattern_csc_matches() {
    assert_eq!(binds("csc($a)", FuncKind::Csc), Expr::sym("x"));
}

#[test]
fn pattern_asin_matches() {
    assert_eq!(binds("asin($a)", FuncKind::Asin), Expr::sym("x"));
}

#[test]
fn pattern_acos_matches() {
    assert_eq!(binds("acos($a)", FuncKind::Acos), Expr::sym("x"));
}

#[test]
fn pattern_atan_matches() {
    assert_eq!(binds("atan($a)", FuncKind::Atan), Expr::sym("x"));
}

#[test]
fn pattern_sinh_matches() {
    assert_eq!(binds("sinh($a)", FuncKind::Sinh), Expr::sym("x"));
}

#[test]
fn pattern_cosh_matches() {
    assert_eq!(binds("cosh($a)", FuncKind::Cosh), Expr::sym("x"));
}

#[test]
fn pattern_tanh_matches() {
    assert_eq!(binds("tanh($a)", FuncKind::Tanh), Expr::sym("x"));
}

#[test]
fn pattern_sign_matches() {
    assert_eq!(binds("sign($a)", FuncKind::Sign), Expr::sym("x"));
}

#[test]
fn m3_pattern_functions_require_arity_one() {
    for text in ["sin($a, $b)", "cos()", "cosh($a, $b)", "sign()"] {
        assert!(Pattern::parse(text).is_err(), "{text}");
    }
}

#[test]
fn unknown_pattern_function_is_rejected() {
    assert!(Pattern::parse("unknown_fn($a)").is_err());
}
