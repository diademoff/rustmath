//! Declarative YAML rule engine: schema, patterns, matcher and predicates.
//!
//! Rules are embedded at compile time by [`registry::RuleRegistry::builtin`];
//! [`validate_rule`] parses and cross-checks one YAML spec, and
//! [`registry::validate_registry`] builds the deterministic registry.

use core::fmt;

use serde::Deserialize;
use serde::Deserializer;
use serde::de;

use crate::ast::{MethodId, PhaseId, TopicId};

pub mod matcher;
pub mod pattern;
pub mod predicates;
pub mod registry;
pub mod schema;

pub use matcher::{MAX_BINDINGS_PER_RULE, match_pattern};
pub use pattern::Pattern;
pub use predicates::{PredicateKind, eval_predicate, eval_require};
pub use registry::{RuleRegistry, validate_registry, validate_rule};
pub use schema::{
    CompiledRule, ObligationKind, ObligationSpec, PredicateCall, RuleBoundaryCase, RuleNegCase,
    RuleSpec, RuleTestCase, RuleTestMatrix,
};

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

/// Kernel names dispatched by the M1 runtime.
pub const KNOWN_KERNELS: &[&str] = &[
    "compute_discriminant",
    "factor_quadratic",
    "zero_product_split",
    "quadratic_formula_two_real",
    "quadratic_formula_double_root",
    "quadratic_no_real_roots",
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

pub(crate) fn de_topic<'de, D: Deserializer<'de>>(deserializer: D) -> Result<TopicId, D::Error> {
    let text = String::deserialize(deserializer)?;
    match text.as_str() {
        "arithmetic" => Ok(TopicId::Arithmetic),
        "linear_equations" => Ok(TopicId::LinearEquations),
        "quadratic_equations" => Ok(TopicId::QuadraticEquations),
        other => Err(de::Error::custom(format!("unknown topic {other:?}"))),
    }
}

pub(crate) fn de_phase<'de, D: Deserializer<'de>>(deserializer: D) -> Result<PhaseId, D::Error> {
    let text = String::deserialize(deserializer)?;
    let phase = match text.as_str() {
        "normalize_expr" => PhaseId::NormalizeExpr,
        "eval_exact_arith" => PhaseId::EvalExactArith,
        "reduce_fractions" => PhaseId::ReduceFractions,
        "final_canonical" => PhaseId::FinalCanonical,
        "normalize_sides" => PhaseId::NormalizeSides,
        "move_vars_left" => PhaseId::MoveVarsLeft,
        "move_consts_right" => PhaseId::MoveConstsRight,
        "combine_like_terms" => PhaseId::CombineLikeTerms,
        "divide_leading_coeff" => PhaseId::DivideLeadingCoeff,
        "normalize_standard_form" => PhaseId::NormalizeStandardForm,
        "identify_coeffs" => PhaseId::IdentifyCoeffs,
        "compute_discriminant" => PhaseId::ComputeDiscriminant,
        "apply_quadratic_formula" => PhaseId::ApplyQuadraticFormula,
        "simplify_radicals" => PhaseId::SimplifyRadicals,
        "factor_quadratic" => PhaseId::FactorQuadratic,
        "zero_product_split" => PhaseId::ZeroProductSplit,
        "solve_linear_factors" => PhaseId::SolveLinearFactors,
        "verify_answer" => PhaseId::VerifyAnswer,
        other => return Err(de::Error::custom(format!("unknown phase {other:?}"))),
    };
    Ok(phase)
}

pub(crate) fn de_methods<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Vec<MethodId>, D::Error> {
    let names = Vec::<String>::deserialize(deserializer)?;
    names
        .iter()
        .map(|name| match name.as_str() {
            "arithmetic_standard" => Ok(MethodId::ArithmeticStandard),
            "linear_standard" => Ok(MethodId::LinearStandard),
            "quadratic_formula" => Ok(MethodId::QuadraticFormula),
            "quadratic_factoring" => Ok(MethodId::QuadraticFactoring),
            other => Err(de::Error::custom(format!("unknown method {other:?}"))),
        })
        .collect()
}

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
        for text in ["$a $b", "$a +", "($a", "sin($a)", "-x"] {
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
