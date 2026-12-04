//! YAML rule schema and compiled-rule representation.
//!
//! A [`RuleSpec`] mirrors `docs/PLAN.md` §3.1 exactly. Validation lives in
//! [`super::validate_rule`] and [`super::validate_registry`].

use std::collections::BTreeMap;

use serde::Deserialize;

use crate::ast::{Domain, Expr, MethodId, PhaseId, SymbolId, TopicId};

use super::RuleError;
use super::matcher;
use super::pattern::Pattern;
use super::predicates::{self, PredicateKind};

/// One `require` entry: a closed predicate plus its argument templates.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct PredicateCall {
    /// Predicate name.
    pub pred: PredicateKind,
    /// Argument templates; metavariables start with `$`.
    #[serde(default)]
    pub args: Vec<String>,
}

/// Typed verification obligation declared by a rule.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum ObligationKind {
    /// Algebraic identity of the whole expression.
    ExprIdentity,
    /// Equality preserved by adding/subtracting one term.
    EqAddSub,
    /// Equality preserved by scaling with a nonzero factor.
    EqScale,
    /// Roots satisfy the original equation.
    Substitution,
    /// Roots are complete for the polynomial degree.
    RootIsolation,
    /// The equation provably has no solution.
    NoSolutionProof,
    /// The equation is an identity.
    IdentityProof,
}

/// Obligation section of a rule spec.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct ObligationSpec {
    /// Obligation family.
    pub kind: ObligationKind,
    /// Optional factor template for [`ObligationKind::EqScale`].
    #[serde(default)]
    pub factor: Option<String>,
    /// Optional degree template for [`ObligationKind::RootIsolation`].
    #[serde(default)]
    pub degree: Option<String>,
}

/// One positive test case.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleTestCase {
    /// Protocol input.
    pub input: String,
    /// Target variable name.
    #[serde(default)]
    pub target: Option<String>,
    /// Expected protocol output after one rewrite.
    pub expected_after: String,
}

/// One negative test case: the rule must not apply.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleNegCase {
    /// Protocol input.
    pub input: String,
    /// Target variable name.
    #[serde(default)]
    pub target: Option<String>,
    /// Why the rule must not apply.
    pub reason: String,
}

/// One domain-boundary test case.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleBoundaryCase {
    /// Protocol input.
    pub input: String,
    /// Target variable name.
    #[serde(default)]
    pub target: Option<String>,
    /// Whether the rule must apply.
    pub expected_applicable: bool,
    /// Why this boundary behaves as expected.
    pub reason: String,
}

/// Mandatory co-located test matrix.
#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleTestMatrix {
    /// Cases that must rewrite.
    #[serde(default)]
    pub positive: Vec<RuleTestCase>,
    /// Cases that must not rewrite.
    #[serde(default)]
    pub negative: Vec<RuleNegCase>,
    /// Domain-boundary cases with an explicit expectation.
    #[serde(default)]
    pub domain_boundary: Vec<RuleBoundaryCase>,
}

/// One YAML rule specification.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleSpec {
    /// Unique snake_case rule id.
    pub id: String,
    /// Schema version; must be `1`.
    pub version: u32,
    /// Closed topic.
    #[serde(deserialize_with = "super::de_topic")]
    pub topic: TopicId,
    /// Closed plan phase.
    #[serde(deserialize_with = "super::de_phase")]
    pub phase: PhaseId,
    /// Non-empty list of methods using this rule.
    #[serde(deserialize_with = "super::de_methods")]
    pub methods: Vec<MethodId>,
    /// Selection priority; higher runs first.
    pub priority: i32,
    /// Match pattern (mutually exclusive with `kernel`).
    #[serde(rename = "match", default)]
    pub match_pattern: Option<String>,
    /// Rewrite template (mutually exclusive with `kernel`).
    #[serde(default)]
    pub rewrite: Option<String>,
    /// Named Rust kernel used instead of `match` + `rewrite`.
    #[serde(default)]
    pub kernel: Option<String>,
    /// Predicates that must all hold.
    #[serde(default)]
    pub require: Vec<PredicateCall>,
    /// Domain guards added by the rule.
    #[serde(default)]
    pub domain_add: Vec<String>,
    /// Verification obligation.
    pub obligation: ObligationSpec,
    /// Didactic explanation key.
    pub explain_key: String,
    /// Explanation arguments, in `ARGn` order.
    #[serde(default)]
    pub explain_args: Vec<String>,
    /// Mandatory test matrix.
    pub tests: RuleTestMatrix,
}

impl RuleSpec {
    /// Parses one YAML document into a rule spec (syntax only).
    ///
    /// # Errors
    ///
    /// Returns [`RuleError::Yaml`] for unreadable YAML.
    pub fn from_yaml(source: &str) -> Result<Self, RuleError> {
        serde_yml::from_str(source).map_err(|error| RuleError::Yaml(error.to_string()))
    }
}

/// A validated rule with its parsed templates.
#[derive(Clone, Debug)]
pub struct CompiledRule {
    spec: RuleSpec,
    pattern: Option<Pattern>,
    rewrite: Option<Pattern>,
}

impl CompiledRule {
    pub(crate) fn new(spec: RuleSpec, pattern: Option<Pattern>, rewrite: Option<Pattern>) -> Self {
        Self {
            spec,
            pattern,
            rewrite,
        }
    }

    /// Returns the underlying spec.
    #[must_use]
    pub fn spec(&self) -> &RuleSpec {
        &self.spec
    }

    /// Returns the rule id.
    #[must_use]
    pub fn id(&self) -> &str {
        &self.spec.id
    }

    /// Returns true when the rule dispatches to a Rust kernel.
    #[must_use]
    pub fn is_kernel(&self) -> bool {
        self.spec.kernel.is_some()
    }

    /// Returns the parsed match pattern, if any.
    #[must_use]
    pub fn pattern(&self) -> Option<&Pattern> {
        self.pattern.as_ref()
    }

    /// Returns every binding of the match pattern on `expr`.
    #[must_use]
    pub fn match_bindings(
        &self,
        expr: &Expr,
        target: Option<&SymbolId>,
    ) -> Vec<BTreeMap<String, Expr>> {
        self.pattern
            .as_ref()
            .map(|pattern| matcher::match_pattern(pattern, expr, target))
            .unwrap_or_default()
    }

    /// Applies the rule once, returning every predicate-approved rewrite.
    ///
    /// # Errors
    ///
    /// Propagates pattern instantiation and predicate evaluation failures.
    pub fn rewrite_once(
        &self,
        expr: &Expr,
        target: Option<&SymbolId>,
        domain: &Domain,
    ) -> Result<Vec<Expr>, RuleError> {
        let (Some(pattern), Some(template)) = (self.pattern.as_ref(), self.rewrite.as_ref()) else {
            return Ok(Vec::new());
        };
        let mut results = Vec::new();
        for env in matcher::match_pattern(pattern, expr, target) {
            if !predicates::eval_require(&self.spec.require, &env, domain)? {
                continue;
            }
            results.push(template.instantiate(&env)?);
        }
        Ok(results)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod predicate_tests {
    use super::PredicateKind;
    use crate::ast::{Constraint, Domain, Expr};
    use crate::rules::predicates::eval_predicate;
    use crate::rules::schema::PredicateCall;
    use std::collections::BTreeMap;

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
    fn numeric_kind_predicates() {
        assert!(eval(PredicateKind::IsInteger, &["2"], &[]));
        assert!(!eval(
            PredicateKind::IsInteger,
            &["$a"],
            &[("$a", Expr::rat(1, 2))]
        ));
        assert!(eval(
            PredicateKind::IsRational,
            &["$a"],
            &[("$a", Expr::rat(1, 2))]
        ));
        assert!(eval(PredicateKind::IsConstant, &["2"], &[]));
        assert!(!eval(
            PredicateKind::IsConstant,
            &["$a"],
            &[("$a", Expr::sym("x"))]
        ));
    }

    #[test]
    fn is_zero_uses_canonical_form() {
        assert!(eval(
            PredicateKind::IsZero,
            &["$a"],
            &[("$a", Expr::add(vec![Expr::int(2), Expr::int(-2)]))]
        ));
        assert!(!eval(PredicateKind::IsZero, &["3"], &[]));
    }

    #[test]
    fn is_nonzero_accepts_numbers_and_guards() {
        assert!(eval(PredicateKind::IsNonzero, &["3"], &[]));
        assert!(!eval(
            PredicateKind::IsNonzero,
            &["$a"],
            &[("$a", Expr::sym("x"))]
        ));
        let mut domain = Domain::real();
        domain.insert(Constraint::non_zero(Expr::sym("x")));
        let bindings = env(&[("$a", Expr::sym("x"))]);
        assert!(
            eval_predicate(&call(PredicateKind::IsNonzero, &["$a"]), &bindings, &domain).unwrap()
        );
    }

    #[test]
    fn is_free_of_and_contains_var() {
        let x = [("$target", Expr::sym("x"))];
        assert!(eval(PredicateKind::IsFreeOf, &["3", "$target"], &x));
        let with_x = [("$a", Expr::sym("x")), ("$target", Expr::sym("x"))];
        assert!(eval(
            PredicateKind::ContainsVar,
            &["$a", "$target"],
            &with_x
        ));
        assert!(!eval(PredicateKind::ContainsVar, &["3", "$target"], &x));
    }

    #[test]
    fn gcd_gt_one_requires_two_integers() {
        assert!(eval(PredicateKind::GcdGtOne, &["6", "8"], &[]));
        assert!(!eval(PredicateKind::GcdGtOne, &["6", "5"], &[]));
        assert!(!eval(
            PredicateKind::GcdGtOne,
            &["$a", "8"],
            &[("$a", Expr::sym("x"))]
        ));
    }
}
