//! YAML schema validation coverage for the rule DSL.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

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
