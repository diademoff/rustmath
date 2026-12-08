//! Declarative YAML rule engine: schema, patterns, matcher and predicates.
//!
//! Rules are embedded at compile time by [`registry::RuleRegistry::builtin`];
//! [`validate_rule`] parses and cross-checks one YAML spec, and
//! [`registry::validate_registry`] builds the deterministic registry.

use core::fmt;

mod builtin_sources;
pub(crate) mod m4_obligations;
pub mod matcher;
pub mod pattern;
mod pattern_func;
pub mod predicates;
pub mod registry;
pub mod schema;

mod serde_ids;

pub(crate) use m4_obligations::m4_rule_obligation;
pub use matcher::{MAX_BINDINGS_PER_RULE, match_pattern};
pub use pattern::Pattern;
pub use predicates::{PredicateKind, eval_predicate, eval_require};
pub use registry::{RuleRegistry, validate_registry, validate_rule};
pub use schema::{
    CompiledRule, ObligationKind, ObligationSpec, PredicateCall, RuleBoundaryCase, RuleNegCase,
    RuleSpec, RuleTestCase, RuleTestMatrix,
};
pub(crate) use serde_ids::{de_matrix_step, de_methods, de_phase, de_topic};

/// Errors produced while parsing or validating rules.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum RuleError {
    /// YAML could not be deserialized.
    Yaml(String),
    /// Rule id is empty or not snake_case.
    InvalidId(String),
    /// Schema version is not `1`.
    UnsupportedVersion {
        /// Rule id.
        id: String,
        /// Declared version.
        version: u32,
    },
    /// `methods` is empty.
    EmptyMethods(String),
    /// A mandatory test section is empty.
    EmptyTests {
        /// Rule id.
        id: String,
        /// Section name.
        section: &'static str,
    },
    /// `kernel` and `match`/`rewrite` are both present.
    ModeConflict(String),
    /// Neither a kernel nor a full match/rewrite pair is present.
    MissingBody(String),
    /// Pattern syntax is invalid.
    InvalidPattern(String),
    /// A template references a metavariable that the match does not bind.
    UnboundMetavar {
        /// Rule id (empty when instantiation is caller-driven).
        rule: String,
        /// Metavariable name.
        name: String,
    },
    /// A kernel explanation argument is not a valid identifier.
    UnknownMetavar {
        /// Rule id (empty when instantiation is caller-driven).
        rule: String,
        /// Metavariable name.
        name: String,
    },
    /// Predicate arguments are malformed.
    InvalidPredicate {
        /// Rule id.
        rule: String,
        /// Predicate name.
        pred: PredicateKind,
        /// Human-readable detail.
        detail: String,
    },
    /// Two rules share an id.
    DuplicateId(String),
    /// Canonicalization failed while evaluating a predicate.
    Canon(String),
    /// A polynomial degree could not be computed.
    DegreeUnsupported(String),
    /// The obligation section is inconsistent.
    InvalidObligation(String),
    /// A rule names a kernel that does not exist.
    UnknownKernel {
        /// Rule id.
        id: String,
        /// Declared kernel name.
        kernel: String,
    },
}

/// Kernel hook names dispatched by the M1, M2 and M3 runtimes.
#[rustfmt::skip]
pub const KNOWN_KERNELS: &[&str] = &[
    // M1
    "compute_discriminant", "factor_quadratic", "zero_product_split",
    "quadratic_formula_two_real", "quadratic_formula_double_root", "quadratic_no_real_roots",
    "apply_vieta", "complete_square_step", "complete_square_solve", "complete_square_no_real",
    "arith_mixed_to_improper",
    "arith_percent_to_frac", "arith_gcd_euclid", "arith_lcm_from_gcd", "arith_mod_eval",
    "arith_prime_factor", "radical_denest",
    // M2
    "poly_expand", "poly_factor_rational_roots", "rational_together", "rational_cancel_gcd",
    "powers_logs_simplify", "higher_poly_solve", "rational_eq_solve", "radical_eq_solve",
    "exp_eq_solve", "log_eq_solve", "abs_eq_solve", "param_eq_solve", "literal_solve",
    "ineq_linear_solve", "ineq_poly_sign_chart", "ineq_rational_sign_chart", "ineq_abs_solve",
    "ineq_transcendental_solve", "ineq_param_solve", "ineq_system_intersect", "ineq_system_empty",
    "poly_long_division", "system_gaussian_rref", "system_substitution",
    "system_elimination", "system_cramer", "system_matrix_inverse", "system_parametric_solve",
    "system_nonlinear_solve",
    // M3
    "trig_evaluate", "trig_eq_solve", "trig_ineq_solve",
    "deriv_solve", "deriv_higher_order", "deriv_implicit", "deriv_grad", "taylor_expand",
    "limit_direct", "limit_algebraic", "limit_lhopital", "limit_taylor",
    "integrate_table", "integrate_substitution", "integrate_by_parts", "integrate_partial_fractions",
    "integrate_definite", "integrate_improper", "eval_bar_solve", "area_split_zeros",
    // M4 (one kernel per M4 rule; engines land in M4-06..M4-10)
    "complex_arith_eval", "complex_polar_form", "complex_poly_roots",
    "comb_factorial_eval", "comb_choose_perm_eval", "comb_binomial_expand",
    "matrix_arith_eval", "matrix_det_eval", "matrix_inverse_eval", "matrix_rank_eval",
    "matrix_eigen_eval", "vector_ops_eval",
    "matrix_lu_decomp", "matrix_qr_decomp", "matrix_nullspace", "matrix_colspace",
    "sum_finite_eval", "series_convergence_test", "series_power_radius",
    "conic_classify_canonical", "func_analyze_properties",
    "ode_first_separable", "ode_first_linear", "ode_first_bernoulli", "ode_first_homogeneous",
    "ode_first_exact", "ode_second_const_coeff", "ode_apply_ivp",
    "ode_cauchy_euler", "ode_higher_order", "ode_system_2x2",
    "laplace_direct", "laplace_inverse",
];

impl fmt::Display for RuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Yaml(detail) => write!(f, "invalid YAML: {detail}"),
            Self::InvalidId(id) => write!(f, "invalid rule id {id:?}"),
            Self::UnsupportedVersion { id, version } => {
                write!(f, "rule {id:?} has version {version}, expected 1")
            }
            Self::EmptyMethods(id) => write!(f, "rule {id:?} declares no methods"),
            Self::EmptyTests { id, section } => {
                write!(f, "rule {id:?} has an empty {section} test list")
            }
            Self::ModeConflict(id) => {
                write!(f, "rule {id:?} combines kernel with match/rewrite")
            }
            Self::MissingBody(id) => {
                write!(f, "rule {id:?} has neither kernel nor match/rewrite")
            }
            Self::InvalidPattern(detail) => write!(f, "invalid pattern: {detail}"),
            Self::UnboundMetavar { rule, name } => {
                write!(f, "rule {rule:?} references unbound metavariable {name}")
            }
            Self::UnknownMetavar { rule, name } => {
                write!(f, "rule {rule:?} has invalid explanation argument {name:?}")
            }
            Self::InvalidPredicate { rule, pred, detail } => {
                write!(f, "rule {rule:?} predicate {pred:?}: {detail}")
            }
            Self::DuplicateId(id) => write!(f, "duplicate rule id {id:?}"),
            Self::Canon(detail) => write!(f, "canonicalization failed: {detail}"),
            Self::DegreeUnsupported(detail) => write!(f, "degree unsupported: {detail}"),
            Self::InvalidObligation(detail) => write!(f, "invalid obligation: {detail}"),
            Self::UnknownKernel { id, kernel } => {
                write!(f, "rule {id:?} declares unknown kernel {kernel:?}")
            }
        }
    }
}

impl std::error::Error for RuleError {}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use std::collections::BTreeMap;

    use super::{Pattern, RuleError};
    use crate::ast::Expr;

    fn env(pairs: &[(&str, Expr)]) -> BTreeMap<String, Expr> {
        pairs
            .iter()
            .map(|(key, value)| ((*key).to_string(), value.clone()))
            .collect()
    }

    #[test]
    fn subtraction_and_division_desugar() {
        assert!(matches!(
            Pattern::parse("$a - $b").unwrap(),
            Pattern::Add(_)
        ));
        assert!(matches!(
            Pattern::parse("$a / $b").unwrap(),
            Pattern::Mul(_)
        ));
    }

    #[test]
    fn relation_patterns_parse_and_instantiate() {
        assert!(matches!(
            Pattern::parse("$lhs = $rhs").unwrap(),
            Pattern::Rel(crate::RelOp::Eq, _, _)
        ));
        let value = Pattern::parse("$a + $b")
            .unwrap()
            .instantiate(&env(&[("$a", Expr::sym("x")), ("$b", Expr::int(3))]))
            .unwrap();
        assert_eq!(value, Expr::add(vec![Expr::sym("x"), Expr::int(3)]));
    }

    #[test]
    fn pattern_instantiate_rejects_unbound_names() {
        let pattern = Pattern::parse("$a + $missing").unwrap();
        assert!(matches!(
            pattern.instantiate(&env(&[("$a", Expr::int(1))])),
            Err(RuleError::UnboundMetavar { .. })
        ));
    }

    #[test]
    fn malformed_patterns_and_metavars() {
        for text in ["$a $b", "$a +", "($a", "unknown_fn($a)", "-x"] {
            assert!(Pattern::parse(text).is_err(), "{text}");
        }
        let names: Vec<_> = Pattern::parse("$a + $a * $b")
            .unwrap()
            .metavars()
            .into_iter()
            .collect();
        assert_eq!(names, vec!["$a".to_string(), "$b".to_string()]);
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod predicate_degree_tests {
    use std::collections::BTreeMap;

    use crate::ast::{Domain, Expr};
    use crate::rules::predicates::{PredicateKind, eval_predicate, eval_require};
    use crate::rules::schema::PredicateCall;

    fn call(pred: PredicateKind, args: &[&str]) -> PredicateCall {
        PredicateCall {
            pred,
            args: args.iter().map(|arg| (*arg).to_string()).collect(),
        }
    }

    fn env(pairs: &[(&str, Expr)]) -> BTreeMap<String, Expr> {
        pairs
            .iter()
            .map(|(key, value)| ((*key).to_string(), value.clone()))
            .collect()
    }

    fn eval(pred: PredicateKind, args: &[&str], bindings: &[(&str, Expr)]) -> bool {
        eval_predicate(&call(pred, args), &env(bindings), &Domain::real()).unwrap()
    }

    #[test]
    fn perfect_square_and_rational_root_checks() {
        assert!(eval(PredicateKind::IsPerfectSquare, &["9"], &[]));
        assert!(eval(
            PredicateKind::IsPerfectSquare,
            &["$a"],
            &[("$a", Expr::rat(4, 9))]
        ));
        assert!(!eval(PredicateKind::IsPerfectSquare, &["-4"], &[]));
        assert!(!eval(PredicateKind::IsPerfectSquare, &["2"], &[]));
        assert!(eval(
            PredicateKind::HasRationalRoots,
            &["1", "-5", "6"],
            &[]
        ));
        assert!(!eval(
            PredicateKind::HasRationalRoots,
            &["1", "0", "2"],
            &[]
        ));
    }

    #[test]
    fn degree_eq_measures_polynomials() {
        let squared = [
            ("$a", Expr::pow(Expr::sym("x"), Expr::int(2))),
            ("$target", Expr::sym("x")),
        ];
        assert!(eval(
            PredicateKind::DegreeEq,
            &["$a", "$target", "2"],
            &squared
        ));
        assert!(!eval(
            PredicateKind::DegreeEq,
            &["$a", "$target", "1"],
            &squared
        ));
        let sum = Expr::add(vec![
            Expr::sym("x"),
            Expr::pow(Expr::sym("x"), Expr::int(2)),
        ]);
        assert!(eval(
            PredicateKind::DegreeEq,
            &["$a", "$target", "2"],
            &[("$a", sum), ("$target", Expr::sym("x"))]
        ));
    }

    #[test]
    fn m1_numeric_and_domain_predicates_still_hold() {
        let half = [("$a", Expr::rat(1, 2))];
        let x = [("$a", Expr::sym("x")), ("$target", Expr::sym("x"))];
        assert!(eval(PredicateKind::IsInteger, &["2"], &[]));
        assert!(!eval(PredicateKind::IsInteger, &["$a"], &half));
        assert!(eval(PredicateKind::IsRational, &["$a"], &half));
        assert!(eval(PredicateKind::IsConstant, &["2"], &[]));
        assert!(!eval(PredicateKind::IsConstant, &["$a"], &x));
        let zero = [("$a", Expr::add(vec![Expr::int(2), Expr::int(-2)]))];
        assert!(eval(PredicateKind::IsZero, &["$a"], &zero));
        assert!(!eval(PredicateKind::IsZero, &["3"], &[]));
        let mut domain = Domain::real();
        domain.insert(crate::ast::Constraint::non_zero(Expr::sym("x")));
        assert!(
            eval_predicate(&call(PredicateKind::IsNonzero, &["$a"]), &env(&x), &domain).unwrap()
        );
        assert!(eval(PredicateKind::IsFreeOf, &["3", "$target"], &x));
        assert!(eval(PredicateKind::ContainsVar, &["$a", "$target"], &x));
        assert!(eval(PredicateKind::GcdGtOne, &["6", "8"], &[]));
    }

    #[test]
    fn require_rejects_invalid_predicates() {
        let calls = [
            call(PredicateKind::IsInteger, &["2"]),
            call(PredicateKind::IsZero, &["2"]),
        ];
        assert!(!eval_require(&calls, &env(&[]), &Domain::real()).unwrap());
        assert!(
            eval_predicate(
                &call(PredicateKind::GcdGtOne, &["2"]),
                &env(&[]),
                &Domain::real()
            )
            .is_err()
        );
    }
}
