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

#[test]
fn builtin_registry_ids_are_sorted() {
    let registry = builtin();
    let key = |rule: &CompiledRule| {
        (
            rule.spec().phase,
            rule.spec().methods.iter().min().copied(),
            std::cmp::Reverse(rule.spec().priority),
            rule.id().to_owned(),
        )
    };
    assert!(
        registry
            .rules()
            .windows(2)
            .all(|pair| key(&pair[0]) < key(&pair[1]))
    );
    for required in [
        "add_int",
        "reduce_fraction",
        "divide_leading_coeff",
        "quad_formula_two_real",
        "poly_higher_factor_roots",
        "rational_eq_clear_denom",
        "radical_eq_isolate_square",
    ] {
        assert!(registry.get(required).is_some(), "missing rule {required}");
    }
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
