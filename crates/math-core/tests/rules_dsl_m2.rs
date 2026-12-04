//! M2 coverage for rule DSL topics, phases, methods, obligations, predicates and patterns.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{Constraint, Domain, Expr, FuncKind, MathConst, MethodId, PhaseId, TopicId};
use math_core::rules::{
    KNOWN_KERNELS, Pattern, PredicateCall, PredicateKind, RuleError, RuleSpec, eval_predicate,
    match_pattern, validate_registry, validate_rule,
};
const POS: PredicateKind = PredicateKind::IsPositive;
const NEG: PredicateKind = PredicateKind::IsNegative;
const RAT: PredicateKind = PredicateKind::IsRationalExpr;
const EVEN: PredicateKind = PredicateKind::IsEvenInt;
const ODD: PredicateKind = PredicateKind::IsOddInt;
fn env(pairs: &[(&str, Expr)]) -> BTreeMap<String, Expr> {
    pairs
        .iter()
        .map(|(k, v)| ((*k).to_string(), v.clone()))
        .collect()
}
fn call(pred: PredicateKind, args: &[&str]) -> PredicateCall {
    PredicateCall {
        pred,
        args: args.iter().map(|arg| (*arg).to_string()).collect(),
    }
}
fn eval_in(pred: PredicateKind, args: &[&str], bindings: &[(&str, Expr)], domain: &Domain) -> bool {
    eval_predicate(&call(pred, args), &env(bindings), domain).unwrap()
}
fn eval(pred: PredicateKind, args: &[&str], bindings: &[(&str, Expr)]) -> bool {
    eval_in(pred, args, bindings, &Domain::real())
}
fn pattern(text: &str) -> Pattern {
    Pattern::parse(text).unwrap()
}
fn matches(text: &str, expr: &Expr) -> usize {
    match_pattern(&pattern(text), expr, None).len()
}
fn base_yaml() -> String {
    concat!(
        "id: m2_kernel_rule\nversion: 1\ntopic: polynomials\nphase: factor_polynomial\n",
        "methods: [poly_factoring]\npriority: 100\nkernel: poly_expand\n",
        "obligation: { kind: expr_identity }\nexplain_key: poly_expand\ntests:\n",
        "  positive:\n    - { input: \"{x}\", target: \"x\", expected_after: \"{x}\" }\n",
        "  negative:\n    - { input: \"{y}\", target: \"x\", reason: \"other variable\" }\n",
        "  domain_boundary:\n    - { input: \"{x}\", target: \"x\", expected_applicable: true, reason: \"total\" }\n",
    )
    .to_string()
}
fn spec_with(id: &str) -> RuleSpec {
    RuleSpec::from_yaml(&base_yaml().replace("id: m2_kernel_rule", &format!("id: {id}"))).unwrap()
}
fn predicate_yaml() -> String {
    base_yaml().replace(
        "kernel: poly_expand",
        concat!(
            "match: \"$a\"\nrewrite: \"$a\"\nrequire:\n",
            "  - { pred: is_positive, args: [\"$a\"] }\n",
            "  - { pred: is_negative, args: [\"$a\"] }\n",
            "  - { pred: is_rational_expr, args: [\"$a\", \"$target\"] }\n",
            "  - { pred: is_even_int, args: [\"$a\"] }\n",
            "  - { pred: is_odd_int, args: [\"$a\"] }",
        ),
    )
}
// --- M2 pattern functions ----------------------------------------------------
#[test]
#[rustfmt::skip]
fn function_patterns_match() {
    let x = Expr::sym("x");
    assert_eq!(matches("ln($a)", &Expr::func(FuncKind::Ln, vec![x.clone()])), 1);
    assert_eq!(matches("log10($a)", &Expr::func(FuncKind::Log10, vec![x.clone()])), 1);
    assert_eq!(matches("sqrt($a)", &Expr::func(FuncKind::Sqrt, vec![x.clone()])), 1);
    assert_eq!(matches("abs($a)", &Expr::func(FuncKind::Abs, vec![x])), 1);
}
#[test]
fn log_pattern_binds_radicand_and_base() {
    let expr = Expr::func(FuncKind::Log, vec![Expr::sym("x"), Expr::int(2)]);
    let bindings = match_pattern(&pattern("log($a, $b)"), &expr, None);
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0]["$b"], Expr::int(2));
}
#[test]
fn root_pattern_binds_degree_and_radicand() {
    let expr = Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::sym("x")]);
    let bindings = match_pattern(&pattern("root($n, $a)"), &expr, None);
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0]["$n"], Expr::int(3));
}
#[test]
fn e_constant_parses_matches_and_instantiates() {
    assert_eq!(pattern("e"), Pattern::Const(MathConst::E));
    assert_eq!(matches("e", &Expr::constant(MathConst::E)), 1);
    let value = pattern("e ^ $a")
        .instantiate(&env(&[("$a", Expr::sym("x"))]))
        .unwrap();
    assert_eq!(
        value,
        Expr::pow(Expr::constant(MathConst::E), Expr::sym("x"))
    );
}
#[test]
fn wrong_arity_patterns_are_rejected() {
    for text in [
        "ln($a, $b)",
        "log10($a, $b)",
        "log($a)",
        "root($a)",
        "sqrt($a, $b)",
        "abs($a, $b)",
    ] {
        assert!(
            matches!(Pattern::parse(text), Err(RuleError::InvalidPattern(_))),
            "{text}"
        );
    }
}
#[test]
fn unknown_and_malformed_patterns_are_rejected() {
    for text in ["sin($a)", "$a +", "ln()", "root($a, $b, $c)"] {
        assert!(Pattern::parse(text).is_err(), "{text}");
    }
}
// --- M2 predicates -----------------------------------------------------------
#[test]
#[rustfmt::skip]
fn is_positive_and_is_negative_accept_exact_numbers() {
    assert!(eval(POS, &["5"], &[])); assert!(!eval(POS, &["-2"], &[])); assert!(!eval(POS, &["0"], &[]));
    assert!(eval(NEG, &["-2"], &[])); assert!(!eval(NEG, &["5"], &[])); assert!(!eval(NEG, &["0"], &[]));
}
#[test]
fn is_positive_and_is_negative_use_domain_guards() {
    let x = [("$a", Expr::sym("x"))];
    assert!(!eval(POS, &["$a"], &x));
    let mut domain = Domain::real();
    domain.insert(Constraint::positive(Expr::sym("x")));
    assert!(eval_in(POS, &["$a"], &x, &domain));
    assert!(!eval_in(NEG, &["$a"], &x, &domain));
    let mut negative = Domain::real();
    negative.insert(Constraint::negative(Expr::sym("x")));
    assert!(eval_in(NEG, &["$a"], &x, &negative));
    assert!(!eval_in(POS, &["$a"], &x, &negative));
}
#[test]
fn exact_sign_wins_over_conflicting_domain_guard() {
    let value = [("$a", Expr::int(-2))];
    let mut domain = Domain::real();
    domain.insert(Constraint::positive(Expr::sym("x")));
    assert!(!eval_in(POS, &["$a"], &value, &domain));
    assert!(eval_in(NEG, &["$a"], &value, &domain));
}
#[test]
#[rustfmt::skip]
fn is_rational_expr_accepts_ratios() {
    let x = Expr::sym("x");
    let denom = Expr::add(vec![x.clone(), Expr::int(-1)]);
    let ratio = Expr::mul(vec![x.clone(), Expr::pow(denom.clone(), Expr::int(-1))]);
    let reciprocal = Expr::pow(denom, Expr::int(-1));
    assert!(eval(RAT, &["$a", "$target"], &[("$a", ratio), ("$target", x.clone())]));
    assert!(eval(RAT, &["$a", "$target"], &[("$a", reciprocal), ("$target", x)]));
}
#[test]
#[rustfmt::skip]
fn is_rational_expr_rejects_polynomials_roots_and_other_variables() {
    let x = Expr::sym("x");
    let polynomial = Expr::add(vec![Expr::pow(x.clone(), Expr::int(2)), Expr::int(1)]);
    let root = Expr::func(FuncKind::Sqrt, vec![x.clone()]);
    let ratio = Expr::pow(Expr::add(vec![x.clone(), Expr::int(-1)]), Expr::int(-1));
    assert!(!eval(RAT, &["$a", "$target"], &[("$a", polynomial), ("$target", x.clone())]));
    assert!(!eval(RAT, &["$a", "$target"], &[("$a", x.clone()), ("$target", x.clone())]));
    assert!(!eval(RAT, &["$a", "$target"], &[("$a", root), ("$target", x)]));
    assert!(!eval(RAT, &["$a", "$target"], &[("$a", ratio), ("$target", Expr::sym("y"))]));
}
#[test]
#[rustfmt::skip]
fn parity_predicates_accept_only_exact_integers() {
    for text in ["4", "-2", "0"] { assert!(eval(EVEN, &[text], &[]), "{text}"); }
    for text in ["3", "-3", "1"] { assert!(eval(ODD, &[text], &[]), "{text}"); }
    assert!(!eval(EVEN, &["3"], &[])); assert!(!eval(ODD, &["4"], &[]));
    let half = [("$a", Expr::rat(1, 2))]; let symbol = [("$a", Expr::sym("x"))];
    for value in [&half, &symbol] { assert!(!eval(EVEN, &["$a"], value)); assert!(!eval(ODD, &["$a"], value)); }
}
// --- YAML schema -------------------------------------------------------------
#[test]
#[rustfmt::skip]
fn m2_topics_deserialize() {
    let cases = [
        ("polynomials", TopicId::Polynomials), ("rational_expressions", TopicId::RationalExpressions),
        ("powers_and_logs", TopicId::PowersAndLogs), ("rational_equations", TopicId::RationalEquations),
        ("radical_equations", TopicId::RadicalEquations), ("exponential_equations", TopicId::ExponentialEquations),
        ("logarithmic_equations", TopicId::LogarithmicEquations), ("absolute_equations", TopicId::AbsoluteEquations),
        ("parametric_equations", TopicId::ParametricEquations), ("inequalities", TopicId::Inequalities),
        ("linear_systems", TopicId::LinearSystems),
    ];
    for (name, expected) in cases {
        let yaml = base_yaml().replace("topic: polynomials", &format!("topic: {name}"));
        assert_eq!(RuleSpec::from_yaml(&yaml).unwrap().topic, expected);
    }
}
#[test]
#[rustfmt::skip]
fn m2_phases_deserialize() {
    let cases = [
        ("collect_domain", PhaseId::CollectDomain), ("combine_fractions", PhaseId::CombineFractions),
        ("factor_polynomial", PhaseId::FactorPolynomial), ("clear_denominators", PhaseId::ClearDenominators),
        ("isolate_radical", PhaseId::IsolateRadical), ("raise_both_sides", PhaseId::RaiseBothSides),
        ("isolate_abs", PhaseId::IsolateAbs), ("split_cases", PhaseId::SplitCases),
        ("align_exp_base", PhaseId::AlignExpBase), ("substitute_exponential", PhaseId::SubstituteExponential),
        ("apply_log_rules", PhaseId::ApplyLogRules), ("apply_injective", PhaseId::ApplyInjective),
        ("build_sign_chart", PhaseId::BuildSignChart), ("filter_domain_roots", PhaseId::FilterDomainRoots),
        ("analyze_parameters", PhaseId::AnalyzeParameters), ("eliminate_variable", PhaseId::EliminateVariable),
        ("compute_determinants", PhaseId::ComputeDeterminants), ("invert_matrix", PhaseId::InvertMatrix),
        ("back_substitute", PhaseId::BackSubstitute),
    ];
    for (name, expected) in cases {
        let yaml = base_yaml().replace("phase: factor_polynomial", &format!("phase: {name}"));
        assert_eq!(RuleSpec::from_yaml(&yaml).unwrap().phase, expected);
    }
}
#[test]
#[rustfmt::skip]
fn m2_methods_deserialize() {
    let cases = [
        ("poly_standard", MethodId::PolyStandard), ("poly_factoring", MethodId::PolyFactoring),
        ("rational_standard", MethodId::RationalStandard), ("powers_logs_standard", MethodId::PowersLogsStandard),
        ("higher_poly_rational_roots", MethodId::HigherPolyRationalRoots), ("rational_eq_standard", MethodId::RationalEqStandard),
        ("radical_eq_isolate_square", MethodId::RadicalEqIsolateSquare), ("exponential_eq_standard", MethodId::ExponentialEqStandard),
        ("logarithmic_eq_standard", MethodId::LogarithmicEqStandard), ("absolute_eq_split", MethodId::AbsoluteEqSplit),
        ("parametric_standard", MethodId::ParametricStandard), ("inequality_linear", MethodId::InequalityLinear),
        ("inequality_sign_chart", MethodId::InequalitySignChart), ("inequality_abs_split", MethodId::InequalityAbsSplit),
        ("inequality_transcendental", MethodId::InequalityTranscendental), ("inequality_parametric", MethodId::InequalityParametric),
        ("system_gaussian", MethodId::SystemGaussian), ("system_substitution", MethodId::SystemSubstitution),
        ("system_elimination", MethodId::SystemElimination), ("system_cramer", MethodId::SystemCramer),
        ("system_matrix_inverse", MethodId::SystemMatrixInverse), ("system_parametric", MethodId::SystemParametric),
    ];
    for (name, expected) in cases {
        let yaml = base_yaml().replace("methods: [poly_factoring]", &format!("methods: [{name}]"));
        assert_eq!(RuleSpec::from_yaml(&yaml).unwrap().methods, vec![expected]);
    }
}
#[test]
fn m2_rule_spec_deserializes() {
    let spec = RuleSpec::from_yaml(&base_yaml()).unwrap();
    assert_eq!(spec.topic, TopicId::Polynomials);
    assert_eq!(spec.phase, PhaseId::FactorPolynomial);
    assert_eq!(spec.methods, vec![MethodId::PolyFactoring]);
    assert_eq!(spec.kernel.as_deref(), Some("poly_expand"));
}
#[test]
fn m2_obligations_deserialize_and_validate() {
    let cases = [
        "inequality_preserved, scale: \"2\", flipped: true",
        "implication_step",
        "apply_injective, injective: odd_root",
        "domain_filter",
        "interval_sign_proof",
        "parametric_case_split",
        "system_equiv_step",
        "system_substitution",
    ];
    for case in cases {
        let yaml = base_yaml().replace(
            "obligation: { kind: expr_identity }",
            &format!("obligation: {{ kind: {case} }}"),
        );
        assert!(
            validate_rule(&RuleSpec::from_yaml(&yaml).unwrap()).is_ok(),
            "{case}"
        );
    }
}
#[test]
fn inequality_obligation_fields_deserialize() {
    let yaml = base_yaml().replace(
        "obligation: { kind: expr_identity }",
        "obligation: { kind: inequality_preserved, scale: \"2\", flipped: true }",
    );
    let spec = RuleSpec::from_yaml(&yaml).unwrap();
    assert_eq!(spec.obligation.scale.as_deref(), Some("2"));
    assert_eq!(spec.obligation.flipped, Some(true));
}
#[test]
fn apply_injective_requires_known_kind() {
    let yaml = base_yaml().replace(
        "obligation: { kind: expr_identity }",
        "obligation: { kind: apply_injective, injective: odd_root }",
    );
    assert!(validate_rule(&RuleSpec::from_yaml(&yaml).unwrap()).is_ok());
    let invalid = RuleSpec::from_yaml(&yaml.replace("odd_root", "bogus")).unwrap();
    assert!(matches!(
        validate_rule(&invalid),
        Err(RuleError::InvalidObligation(_))
    ));
}
#[test]
fn all_known_kernels_validate() {
    for kernel in KNOWN_KERNELS {
        let yaml = base_yaml().replace("kernel: poly_expand", &format!("kernel: {kernel}"));
        assert!(
            validate_rule(&RuleSpec::from_yaml(&yaml).unwrap()).is_ok(),
            "{kernel}"
        );
    }
}
#[test]
fn unknown_kernel_is_rejected() {
    let yaml = base_yaml().replace("kernel: poly_expand", "kernel: not_a_kernel");
    let spec = RuleSpec::from_yaml(&yaml).unwrap();
    assert!(
        matches!(validate_rule(&spec), Err(RuleError::UnknownKernel { kernel, .. }) if kernel == "not_a_kernel")
    );
}
#[test]
#[rustfmt::skip]
fn unknown_closed_values_are_rejected_by_serde() {
    for (from, to) in [
        ("topic: polynomials", "topic: algebra"), ("phase: factor_polynomial", "phase: nope"),
        ("methods: [poly_factoring]", "methods: [poly_magic]"),
        ("obligation: { kind: expr_identity }", "obligation: { kind: magic }"),
        ("obligation: { kind: expr_identity }", "obligation: { kind: apply_injective, injective: odd_root, bogus: 1 }"),
    ] {
        assert!(matches!(RuleSpec::from_yaml(&base_yaml().replace(from, to)), Err(RuleError::Yaml(_))));
    }
}
#[test]
fn new_predicates_validate_in_yaml() {
    let spec = RuleSpec::from_yaml(&predicate_yaml()).unwrap();
    assert_eq!(spec.require.len(), 5);
    assert!(validate_rule(&spec).is_ok());
}
#[test]
fn wrong_predicate_arity_is_rejected_in_yaml() {
    let yaml = predicate_yaml().replace(
        "is_rational_expr, args: [\"$a\", \"$target\"]",
        "is_rational_expr, args: [\"$a\"]",
    );
    let spec = RuleSpec::from_yaml(&yaml).unwrap();
    assert!(matches!(
        validate_rule(&spec),
        Err(RuleError::InvalidPredicate { .. })
    ));
}
#[test]
fn registry_validates_multiple_m2_specs() {
    let registry = validate_registry(&[spec_with("m2_first"), spec_with("m2_second")]).unwrap();
    assert_eq!(registry.rules().len(), 2);
}
