//! Compile-time embedded rule registry with explicit lexicographic `include_str!` order.

use std::collections::BTreeSet;
use std::sync::OnceLock;

use crate::ast::{MethodId, PhaseId};

use super::pattern::Pattern;
use super::schema::{CompiledRule, ObligationKind, RuleSpec};
use super::{KNOWN_KERNELS, RuleError};

/// Built-in rule sources, lexicographically sorted by path.
#[rustfmt::skip]
const BUILTIN_SOURCES: &[&str] = &[
    include_str!("../../rules/arithmetic/add_fractions_common_denom.yaml"), include_str!("../../rules/arithmetic/add_int.yaml"), include_str!("../../rules/arithmetic/div_exact.yaml"), include_str!("../../rules/arithmetic/div_fractions.yaml"), include_str!("../../rules/arithmetic/mul_fractions.yaml"),
    include_str!("../../rules/arithmetic/mul_int.yaml"), include_str!("../../rules/arithmetic/pow_int.yaml"), include_str!("../../rules/arithmetic/reduce_fraction.yaml"), include_str!("../../rules/arithmetic/sqrt_perfect_square.yaml"), include_str!("../../rules/arithmetic/sub_int.yaml"),
    include_str!("../../rules/linear_equations/combine_linear_terms.yaml"), include_str!("../../rules/linear_equations/divide_leading_coeff.yaml"), include_str!("../../rules/linear_equations/expand_linear_parens.yaml"), include_str!("../../rules/linear_equations/linear_identity.yaml"),
    include_str!("../../rules/linear_equations/linear_no_solution.yaml"), include_str!("../../rules/linear_equations/move_const_right.yaml"), include_str!("../../rules/linear_equations/move_var_left.yaml"),
    include_str!("../../rules/quadratic_equations/quad_degenerate_linear.yaml"), include_str!("../../rules/quadratic_equations/quad_discriminant.yaml"), include_str!("../../rules/quadratic_equations/quad_factor_rational.yaml"),
    include_str!("../../rules/quadratic_equations/quad_formula_double_root.yaml"), include_str!("../../rules/quadratic_equations/quad_formula_two_real.yaml"), include_str!("../../rules/quadratic_equations/quad_no_real_roots.yaml"),
    include_str!("../../rules/quadratic_equations/quad_standard_form.yaml"), include_str!("../../rules/quadratic_equations/quad_zero_product.yaml"),
    include_str!("../../rules/polynomials/poly_diff_squares.yaml"), include_str!("../../rules/polynomials/poly_expand.yaml"),
    include_str!("../../rules/polynomials/poly_factor_common.yaml"), include_str!("../../rules/polynomials/poly_factor_rational_roots.yaml"),
    include_str!("../../rules/powers_logs/abs_nonnegative_arg.yaml"), include_str!("../../rules/powers_logs/exp_zero_or_one.yaml"),
    include_str!("../../rules/powers_logs/log_exact_power.yaml"), include_str!("../../rules/powers_logs/log_product_to_sum.yaml"),
    include_str!("../../rules/powers_logs/pow_same_base_mul.yaml"), include_str!("../../rules/powers_logs/root_nth_exact.yaml"),
    include_str!("../../rules/rational_expr/rational_cancel_gcd.yaml"), include_str!("../../rules/rational_expr/rational_combine_common_denom.yaml"),
    include_str!("../../rules/equations_m2/abs_eq_split_cases.yaml"), include_str!("../../rules/equations_m2/exp_eq_same_base.yaml"),
    include_str!("../../rules/equations_m2/log_eq_exponentiate.yaml"), include_str!("../../rules/equations_m2/param_eq_case_split.yaml"), include_str!("../../rules/equations_m2/poly_higher_factor_roots.yaml"),
    include_str!("../../rules/equations_m2/radical_eq_isolate_square.yaml"),
    include_str!("../../rules/equations_m2/rational_eq_clear_denom.yaml"),
    include_str!("../../rules/inequalities/ineq_abs_split.yaml"),
    include_str!("../../rules/inequalities/ineq_linear_flip_negative.yaml"),
    include_str!("../../rules/inequalities/ineq_linear_isolate.yaml"),
    include_str!("../../rules/inequalities/ineq_param_case_split.yaml"),
    include_str!("../../rules/inequalities/ineq_poly_sign_chart.yaml"),
    include_str!("../../rules/inequalities/ineq_rational_sign_chart.yaml"),
    include_str!("../../rules/systems/system_cramer.yaml"), include_str!("../../rules/systems/system_elimination.yaml"),
    include_str!("../../rules/systems/system_gaussian_rref.yaml"), include_str!("../../rules/systems/system_matrix_inverse.yaml"),
    include_str!("../../rules/systems/system_parametric_split.yaml"),
    include_str!("../../rules/systems/system_substitution.yaml"),
];

/// Deterministic ordered collection of compiled rules.
#[derive(Clone, Debug, Default)]
pub struct RuleRegistry {
    rules: Vec<CompiledRule>,
}

static BUILTIN_REGISTRY: OnceLock<Result<RuleRegistry, RuleError>> = OnceLock::new();

impl RuleRegistry {
    /// Loads and validates every compile-time embedded rule.
    pub fn builtin() -> Result<Self, RuleError> {
        Self::builtin_ref().cloned()
    }

    /// Returns the cached built-in registry.
    pub fn builtin_ref() -> Result<&'static Self, RuleError> {
        BUILTIN_REGISTRY
            .get_or_init(|| {
                let specs = BUILTIN_SOURCES
                    .iter()
                    .map(|source| RuleSpec::from_yaml(source))
                    .collect::<Result<Vec<_>, _>>()?;
                validate_registry(&specs)
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Returns every rule in static order.
    #[must_use]
    pub fn rules(&self) -> &[CompiledRule] {
        &self.rules
    }

    /// Looks up one rule by id.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<&CompiledRule> {
        self.rules.iter().find(|rule| rule.id() == id)
    }

    /// Returns the rules of one `(phase, method)` pair, ordered by
    /// descending priority and then by id.
    #[must_use]
    pub fn for_phase_method(&self, phase: PhaseId, method: MethodId) -> Vec<&CompiledRule> {
        let mut selected: Vec<&CompiledRule> = self
            .rules
            .iter()
            .filter(|rule| rule.spec().phase == phase && rule.spec().methods.contains(&method))
            .collect();
        selected.sort_by(|left, right| {
            right
                .spec()
                .priority
                .cmp(&left.spec().priority)
                .then_with(|| left.id().cmp(right.id()))
        });
        selected
    }

    pub(crate) fn from_compiled(mut rules: Vec<CompiledRule>) -> Self {
        rules.sort_by(|left, right| {
            left.spec()
                .phase
                .cmp(&right.spec().phase)
                .then_with(|| method_key(left).cmp(&method_key(right)))
                .then_with(|| right.spec().priority.cmp(&left.spec().priority))
                .then_with(|| left.id().cmp(right.id()))
        });
        Self { rules }
    }
}

fn method_key(rule: &CompiledRule) -> Option<MethodId> {
    rule.spec().methods.iter().min().copied()
}

/// Validates one rule and parses its templates.
pub fn validate_rule(spec: &RuleSpec) -> Result<CompiledRule, RuleError> {
    check_identity(spec)?;
    let (pattern, rewrite) = compile_body(spec)?;
    let bound = bound_metavars(pattern.as_ref());
    if let Some(template) = &rewrite {
        check_names(&spec.id, template.metavars().iter(), &bound)?;
    }
    check_explanation(spec, &bound)?;
    check_predicates(spec, &bound)?;
    check_obligation(spec, &bound)?;
    check_tests(spec)?;
    Ok(CompiledRule::new(spec.clone(), pattern, rewrite))
}

/// Validates every rule, rejects duplicate ids and builds the registry.
pub fn validate_registry(specs: &[RuleSpec]) -> Result<RuleRegistry, RuleError> {
    let mut seen = BTreeSet::new();
    let mut compiled = Vec::with_capacity(specs.len());
    for spec in specs {
        if !seen.insert(spec.id.clone()) {
            return Err(RuleError::DuplicateId(spec.id.clone()));
        }
        compiled.push(validate_rule(spec)?);
    }
    Ok(RuleRegistry::from_compiled(compiled))
}

fn check_identity(spec: &RuleSpec) -> Result<(), RuleError> {
    if !is_snake_case(&spec.id) {
        return Err(RuleError::InvalidId(spec.id.clone()));
    }
    if spec.version != 1 {
        return Err(RuleError::UnsupportedVersion {
            id: spec.id.clone(),
            version: spec.version,
        });
    }
    if spec.methods.is_empty() {
        return Err(RuleError::EmptyMethods(spec.id.clone()));
    }
    if spec.explain_key.is_empty() {
        return Err(RuleError::InvalidId(format!(
            "empty explain_key in {}",
            spec.id
        )));
    }
    Ok(())
}

fn is_snake_case(value: &str) -> bool {
    let mut chars = value.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

fn compile_body(spec: &RuleSpec) -> Result<(Option<Pattern>, Option<Pattern>), RuleError> {
    let pattern = spec
        .match_pattern
        .as_deref()
        .map(Pattern::parse)
        .transpose()?;
    let rewrite = spec.rewrite.as_deref().map(Pattern::parse).transpose()?;
    match (&pattern, &rewrite, spec.kernel.as_deref()) {
        (Some(_), Some(_), None) => Ok((pattern, rewrite)),
        (None, None, Some(kernel)) if !kernel.is_empty() && KNOWN_KERNELS.contains(&kernel) => {
            Ok((None, None))
        }
        (None, None, Some(kernel)) if !kernel.is_empty() => Err(RuleError::UnknownKernel {
            id: spec.id.clone(),
            kernel: kernel.to_string(),
        }),
        (_, _, Some(_)) => Err(RuleError::ModeConflict(spec.id.clone())),
        _ => Err(RuleError::MissingBody(spec.id.clone())),
    }
}

fn bound_metavars(pattern: Option<&Pattern>) -> BTreeSet<String> {
    let mut bound = BTreeSet::from(["$target".to_string()]);
    if let Some(pattern) = pattern {
        bound.extend(pattern.metavars());
    }
    bound
}

fn check_names<'a>(
    rule: &str,
    names: impl Iterator<Item = &'a String>,
    bound: &BTreeSet<String>,
) -> Result<(), RuleError> {
    for name in names {
        if !bound.contains(name) {
            return Err(RuleError::UnboundMetavar {
                rule: rule.to_string(),
                name: name.clone(),
            });
        }
    }
    Ok(())
}

fn text_metavars(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'$' {
            let start = index;
            index += 1;
            while index < bytes.len()
                && (bytes[index].is_ascii_lowercase()
                    || bytes[index].is_ascii_digit()
                    || bytes[index] == b'_')
            {
                index += 1;
            }
            if index > start + 1 {
                out.push(text[start..index].to_string());
            }
        } else {
            index += 1;
        }
    }
    out
}

fn check_explanation(spec: &RuleSpec, bound: &BTreeSet<String>) -> Result<(), RuleError> {
    for arg in &spec.explain_args {
        check_names(&spec.id, text_metavars(arg).iter(), bound)?;
    }
    for guard in &spec.domain_add {
        check_names(&spec.id, text_metavars(guard).iter(), bound)?;
    }
    Ok(())
}

fn check_predicates(spec: &RuleSpec, bound: &BTreeSet<String>) -> Result<(), RuleError> {
    for call in &spec.require {
        if !call.pred.accepts_arity(call.args.len()) {
            return Err(RuleError::InvalidPredicate {
                rule: spec.id.clone(),
                pred: call.pred,
                detail: format!("wrong arity {}", call.args.len()),
            });
        }
        for arg in &call.args {
            if arg.starts_with('$') {
                check_names(&spec.id, std::iter::once(arg), bound)?;
            }
        }
    }
    Ok(())
}

fn check_obligation(spec: &RuleSpec, bound: &BTreeSet<String>) -> Result<(), RuleError> {
    let obligation = &spec.obligation;
    if obligation.kind == ObligationKind::EqScale && obligation.factor.is_none() {
        return Err(RuleError::InvalidObligation(
            "eq_scale requires factor".to_string(),
        ));
    }
    if obligation.kind == ObligationKind::RootIsolation && obligation.degree.is_none() {
        return Err(RuleError::InvalidObligation(
            "root_isolation requires degree".to_string(),
        ));
    }
    if obligation.kind == ObligationKind::ApplyInjective && obligation.injective_kind().is_none() {
        return Err(RuleError::InvalidObligation(
            "apply_injective requires a known injective kind".to_string(),
        ));
    }
    let sources = [&obligation.factor, &obligation.degree, &obligation.scale];
    for template in sources.into_iter().flatten() {
        check_names(&spec.id, text_metavars(template).iter(), bound)?;
    }
    Ok(())
}

fn check_tests(spec: &RuleSpec) -> Result<(), RuleError> {
    let tests = &spec.tests;
    for (empty, section) in [
        (tests.positive.is_empty(), "positive"),
        (tests.negative.is_empty(), "negative"),
        (tests.domain_boundary.is_empty(), "domain_boundary"),
    ] {
        if empty {
            return Err(RuleError::EmptyTests {
                id: spec.id.clone(),
                section,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::{RuleError, RuleSpec, validate_rule};

    fn spec() -> RuleSpec {
        RuleSpec::from_yaml(
            r#"
id: reduce_fraction
version: 1
topic: arithmetic
phase: reduce_fractions
methods: [arithmetic_standard]
priority: 100
match: "$p / $p"
rewrite: "1"
obligation: { kind: expr_identity }
explain_key: arith_reduce_fraction
tests:
  positive:
    - { input: "{frac({x},{x})}", target: "x", expected_after: "{1}" }
  negative:
    - { input: "{frac({x},{y})}", target: "x", reason: "no common factor" }
  domain_boundary:
    - { input: "{frac({2x},{2})}", target: "x", expected_applicable: false, reason: "numeric factor" }
"#,
        )
        .unwrap()
    }

    #[test]
    fn invalid_specs_are_rejected() {
        let mut version = spec();
        version.version = 2;
        assert!(matches!(
            validate_rule(&version),
            Err(RuleError::UnsupportedVersion { version: 2, .. })
        ));
        let mut methods = spec();
        methods.methods.clear();
        assert!(matches!(
            validate_rule(&methods),
            Err(RuleError::EmptyMethods(_))
        ));
        let mut body = spec();
        body.match_pattern = None;
        body.rewrite = None;
        assert!(matches!(
            validate_rule(&body),
            Err(RuleError::MissingBody(_))
        ));
    }
}
