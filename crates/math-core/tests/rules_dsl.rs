//! End-to-end coverage for the YAML rule DSL, matcher, predicates and spikes.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Domain, Expr, SymbolId};
use math_core::rules::{
    CompiledRule, MAX_BINDINGS_PER_RULE, Pattern, RuleRegistry, match_pattern, validate_registry,
};
use math_core::{CoreNode, CoreNodeType, parse_protocol, to_expr};

fn parse(text: &str) -> Expr {
    to_expr(&parse_protocol(text).unwrap()).unwrap()
}

fn target(name: &Option<String>) -> Option<SymbolId> {
    name.as_deref().map(SymbolId::new)
}

fn builtin() -> RuleRegistry {
    RuleRegistry::builtin().unwrap()
}

fn rule<'a>(registry: &'a RuleRegistry, id: &str) -> &'a CompiledRule {
    registry.get(id).unwrap()
}

fn apply(rule: &CompiledRule, input: &str, target_name: &Option<String>) -> Vec<Expr> {
    let target = target(target_name);
    rule.rewrite_once(&parse(input), target.as_ref(), &Domain::real())
        .unwrap()
}

// --- deterministic matcher ---------------------------------------------------

#[test]
fn add_partitions_are_deterministic() {
    let expr = Expr::add(vec![Expr::int(2), Expr::int(3)]);
    let bindings = match_pattern(&Pattern::parse("$a + $b").unwrap(), &expr, None);
    assert_eq!(bindings.len(), 2);
    assert_eq!(bindings[0]["$a"], Expr::int(2));
    assert_eq!(bindings[1]["$a"], Expr::int(3));
}

#[test]
fn mul_partitions_cover_every_order() {
    let expr = Expr::mul(vec![Expr::int(2), Expr::int(3), Expr::int(5)]);
    let bindings = match_pattern(&Pattern::parse("$a * $b").unwrap(), &expr, None);
    assert_eq!(bindings.len(), 6);
}

#[test]
fn repeated_metavariable_requires_equality() {
    let pattern = Pattern::parse("$a + $a").unwrap();
    let same = Expr::add(vec![Expr::sym("x"), Expr::sym("x")]);
    assert_eq!(match_pattern(&pattern, &same, None).len(), 1);
    let different = Expr::add(vec![Expr::sym("x"), Expr::sym("y")]);
    assert!(match_pattern(&pattern, &different, None).is_empty());
}

#[test]
fn bindings_are_capped_at_the_constant() {
    let expr = Expr::add((1..=6).map(Expr::int).collect());
    let bindings = match_pattern(&Pattern::parse("$a + $b").unwrap(), &expr, None);
    assert_eq!(bindings.len(), MAX_BINDINGS_PER_RULE);
    assert_eq!(MAX_BINDINGS_PER_RULE, 32);
}

#[test]
fn opaque_subtrees_are_never_matched() {
    let expr = Expr::opaque(CoreNode::leaf(CoreNodeType::Constant, "1"));
    assert!(match_pattern(&Pattern::parse("$a").unwrap(), &expr, None).is_empty());
}

#[test]
fn target_is_prebound() {
    let target = SymbolId::new("x");
    let expr = Expr::add(vec![Expr::sym("x"), Expr::sym("x")]);
    let bindings = match_pattern(
        &Pattern::parse("$a + $target").unwrap(),
        &expr,
        Some(&target),
    );
    assert!(
        bindings
            .iter()
            .any(|bound| bound["$target"] == Expr::sym("x"))
    );
}

#[test]
fn relation_pattern_requires_the_same_operator() {
    let expr = Expr::rel(math_core::RelOp::Eq, Expr::int(1), Expr::int(2));
    assert_eq!(
        match_pattern(&Pattern::parse("$a = $b").unwrap(), &expr, None).len(),
        1
    );
    assert!(match_pattern(&Pattern::parse("$a != $b").unwrap(), &expr, None).is_empty());
}

#[test]
fn power_and_function_patterns_match() {
    let expr = Expr::pow(Expr::sym("x"), Expr::int(2));
    assert_eq!(
        match_pattern(&Pattern::parse("$b ^ $e").unwrap(), &expr, None).len(),
        1
    );
    let root = Expr::func(math_core::FuncKind::Sqrt, vec![Expr::sym("x")]);
    assert_eq!(
        match_pattern(&Pattern::parse("sqrt($a)").unwrap(), &root, None).len(),
        1
    );
}
fn check_matrix(registry: &RuleRegistry, id: &str) {
    let rule = rule(registry, id);
    for case in &rule.spec().tests.positive {
        let results = apply(rule, &case.input, &case.target);
        assert!(
            results.contains(&parse(&case.expected_after)),
            "{id} positive {} => {results:?}",
            case.input
        );
    }
    for case in &rule.spec().tests.negative {
        assert!(
            apply(rule, &case.input, &case.target).is_empty(),
            "{id} negative {}",
            case.input
        );
    }
    for case in &rule.spec().tests.domain_boundary {
        let applicable = !apply(rule, &case.input, &case.target).is_empty();
        assert_eq!(applicable, case.expected_applicable, "{id} {}", case.input);
    }
}

// --- embedded registry -------------------------------------------------------

#[test]
fn builtin_registry_loads() {
    assert!(builtin().rules().len() >= 25);
    assert!(builtin().get("missing_rule").is_none());
}

#[rustfmt::skip]
#[test]
fn builtin_registry_ids_are_sorted() {
    let registry = builtin();
    let ids: Vec<_> = registry.rules().iter().map(CompiledRule::id).collect();
    assert_eq!(ids, ["add_int", "div_exact", "mul_int", "pow_int", "sqrt_perfect_square", "sub_int", "poly_expand", "add_fractions_common_denom", "div_fractions", "mul_fractions", "reduce_fraction", "rational_cancel_gcd", "expand_linear_parens", "move_var_left", "move_const_right", "linear_no_solution", "combine_linear_terms", "linear_identity", "divide_leading_coeff", "quad_degenerate_linear", "quad_standard_form", "quad_discriminant", "quad_formula_two_real", "quad_formula_double_root", "quad_no_real_roots", "pow_same_base_mul", "root_nth_exact", "exp_zero_or_one", "abs_nonnegative_arg", "quad_factor_rational", "quad_zero_product", "rational_combine_common_denom", "poly_diff_squares", "poly_factor_common", "poly_factor_rational_roots", "log_exact_power", "log_product_to_sum"]);
}

#[test]
fn registry_orders_one_phase_and_method() {
    let registry = builtin();
    let rules = registry.for_phase_method(
        math_core::PhaseId::NormalizeStandardForm,
        math_core::MethodId::QuadraticFormula,
    );
    assert_eq!(rules.len(), 2);
    assert_eq!(rules[0].id(), "quad_degenerate_linear");
    assert_eq!(rules[1].id(), "quad_standard_form");
}

#[test]
fn empty_registry_is_allowed() {
    assert!(validate_registry(&[]).unwrap().rules().is_empty());
}

#[test]
fn spike_rules_are_declarative() {
    let registry = builtin();
    for id in ["reduce_fraction", "move_const_right", "quad_standard_form"] {
        assert!(!rule(&registry, id).is_kernel());
        assert!(rule(&registry, id).pattern().is_some());
    }
}

#[test]
fn fraction_rule_records_its_domain_guard() {
    assert_eq!(
        rule(&builtin(), "reduce_fraction").spec().domain_add,
        vec!["$p != 0".to_string()]
    );
}

#[test]
fn spike_rule_matrices_hold() {
    let registry = builtin();
    for id in ["reduce_fraction", "move_const_right", "quad_standard_form"] {
        check_matrix(&registry, id);
    }
}
mod schema_validation {
    use math_core::rules::{
        PredicateCall, PredicateKind, RuleError, RuleSpec, validate_registry, validate_rule,
    };

    fn minimal_yaml() -> &'static str {
        r#"
id: reduce_fraction
version: 1
topic: arithmetic
phase: reduce_fractions
methods: [arithmetic_standard]
priority: 100
match: "$p / $p"
rewrite: "1"
require: []
domain_add: ["$p != 0"]
obligation: { kind: expr_identity }
explain_key: arith_reduce_fraction
explain_args: ["$p"]
tests:
  positive:
    - { input: "{frac({x},{x})}", target: "x", expected_after: "{1}" }
  negative:
    - { input: "{frac({x},{y})}", target: "x", reason: "no common factor" }
  domain_boundary:
    - { input: "{frac({2x},{2})}", target: "x", expected_applicable: false, reason: "numeric factor" }
"#
    }

    fn spec() -> RuleSpec {
        RuleSpec::from_yaml(minimal_yaml()).unwrap()
    }

    fn call(pred: PredicateKind, args: &[&str]) -> PredicateCall {
        PredicateCall {
            pred,
            args: args.iter().map(|arg| (*arg).to_string()).collect(),
        }
    }

    #[test]
    fn duplicate_rule_ids_are_rejected() {
        assert!(matches!(
            validate_registry(&[spec(), spec()]),
            Err(RuleError::DuplicateId(id)) if id == "reduce_fraction"
        ));
    }

    #[test]
    fn empty_test_sections_are_rejected() {
        let mut positive = spec();
        positive.tests.positive.clear();
        assert!(matches!(
            validate_rule(&positive),
            Err(RuleError::EmptyTests {
                section: "positive",
                ..
            })
        ));
        let mut boundary = spec();
        boundary.tests.domain_boundary.clear();
        assert!(matches!(
            validate_rule(&boundary),
            Err(RuleError::EmptyTests {
                section: "domain_boundary",
                ..
            })
        ));
    }

    #[test]
    fn unbound_rewrite_metavar_is_rejected() {
        let mut spec = spec();
        spec.rewrite = Some("$foo".to_string());
        assert!(matches!(
            validate_rule(&spec),
            Err(RuleError::UnboundMetavar { name, .. }) if name == "$foo"
        ));
    }

    #[test]
    fn unbound_domain_guard_metavar_is_rejected() {
        let mut spec = spec();
        spec.domain_add = vec!["$missing != 0".to_string()];
        assert!(matches!(
            validate_rule(&spec),
            Err(RuleError::UnboundMetavar { .. })
        ));
    }

    #[test]
    fn malformed_pattern_is_rejected() {
        let mut spec = spec();
        spec.match_pattern = Some("$a +".to_string());
        assert!(matches!(
            validate_rule(&spec),
            Err(RuleError::InvalidPattern(_))
        ));
    }

    #[test]
    fn kernel_conflict_is_rejected() {
        let mut spec = spec();
        spec.kernel = Some("factor_quadratic".to_string());
        assert!(matches!(
            validate_rule(&spec),
            Err(RuleError::ModeConflict(_))
        ));
    }

    #[test]
    fn kernel_names_are_validated() {
        let mut valid = spec();
        valid.match_pattern = None;
        valid.rewrite = None;
        valid.kernel = Some("factor_quadratic".to_string());
        valid.domain_add.clear();
        valid.explain_args.clear();
        assert!(validate_rule(&valid).unwrap().is_kernel());
        valid.kernel = Some("not_a_kernel".to_string());
        assert!(matches!(
            validate_rule(&valid),
            Err(RuleError::UnknownKernel { kernel, .. }) if kernel == "not_a_kernel"
        ));
    }

    #[test]
    fn non_snake_case_id_is_rejected() {
        let mut spec = spec();
        spec.id = "ReduceFraction".to_string();
        assert!(matches!(validate_rule(&spec), Err(RuleError::InvalidId(_))));
    }

    #[test]
    fn wrong_predicate_arity_is_rejected() {
        let mut spec = spec();
        spec.require = vec![call(PredicateKind::GcdGtOne, &["$p"])];
        assert!(matches!(
            validate_rule(&spec),
            Err(RuleError::InvalidPredicate { .. })
        ));
    }

    #[test]
    fn unknown_closed_values_are_rejected_by_serde() {
        for (from, to) in [
            ("phase: reduce_fractions", "phase: unknown_phase"),
            ("methods: [arithmetic_standard]", "methods: [bogus]"),
            ("require: []", "require: [{ pred: is_magic }]"),
        ] {
            let yaml = minimal_yaml().replace(from, to);
            assert!(matches!(
                RuleSpec::from_yaml(&yaml),
                Err(RuleError::Yaml(_))
            ));
        }
    }
}
