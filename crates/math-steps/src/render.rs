//! Projection of verified solver output into localized didactic cards.

use std::collections::BTreeMap;

use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{
    AlternativeSolution, Answer, BaseSet, ConditionalBranch, Confidence, Constraint,
    DivergenceKind, Domain, Expr, MethodId, Solution, Step, SymbolId, Unsupported,
};

use crate::StepsError;
use crate::card::{AlternativeCard, DidacticSolution, Locale, StepCard};
use crate::catalog::Catalog;

/// Renders a verified solution into localized step cards.
///
/// # Errors
///
/// Returns [`StepsError`] when the embedded catalog or rule registry fails to
/// load, or when a step has no explanation entry.
pub fn render_solution(
    solution: &Solution,
    locale: Locale,
) -> Result<DidacticSolution, StepsError> {
    let catalog = Catalog::embedded_ref()?;
    let registry =
        RuleRegistry::builtin_ref().map_err(|error| StepsError::Registry(error.to_string()))?;
    let method_label = catalog.render(method_key(solution.method), &[], locale)?;
    let steps = render_steps(catalog, registry, &solution.steps, locale)?;
    let alternatives = solution
        .alternatives
        .iter()
        .map(|alternative| render_alternative(catalog, registry, alternative, locale))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(DidacticSolution {
        problem: solution.problem.to_string(),
        method_id: solution.method,
        method_label,
        steps,
        answer: render_answer(&solution.answer, locale),
        alternatives,
        domain: render_domain(&solution.domain, locale),
        verified: solution.confidence == Confidence::Proved,
        confidence: solution.confidence,
        confidence_label: render_confidence(solution.confidence, locale),
    })
}

/// Renders a structured unsupported error as a localized sentence.
#[must_use]
pub fn render_unsupported(err: &Unsupported, locale: Locale) -> String {
    let key = match err {
        Unsupported::OutOfScope(_) => "err_out_of_scope",
        Unsupported::NeedsAssumption { .. } => "err_needs_assumption",
        Unsupported::StepLimitExceeded { .. } => "err_step_limit",
        Unsupported::VerificationFailed { .. } => "err_verification_failed",
        Unsupported::ParseFailure(_) => "err_parse_failure",
        _ => "err_out_of_scope",
    };
    Catalog::embedded_ref()
        .and_then(|catalog| catalog.render(key, &[], locale))
        .unwrap_or_else(|_| key.to_owned())
}

fn render_steps(
    catalog: &Catalog,
    registry: &RuleRegistry,
    steps: &[Step],
    locale: Locale,
) -> Result<Vec<StepCard>, StepsError> {
    steps
        .iter()
        .enumerate()
        .map(|(index, step)| render_step(catalog, registry, index, step, locale))
        .collect()
}

fn render_step(
    catalog: &Catalog,
    registry: &RuleRegistry,
    index: usize,
    step: &Step,
    locale: Locale,
) -> Result<StepCard, StepsError> {
    let rule_id = step.rule.as_str();
    let rule = registry.get(rule_id);
    let explain_key = rule
        .map(|rule| rule.spec().explain_key.clone())
        .unwrap_or_else(|| rule_id.to_owned());
    let args = rule.map_or_else(|| step.args.clone(), |rule| ordered_args(rule, step));
    let text = catalog.render(&explain_key, &args, locale)?;
    Ok(StepCard {
        index,
        rule_id: rule_id.to_owned(),
        explain_key,
        text,
        before: step.before.to_string(),
        after: step.after.to_string(),
        verified: step.confidence == Confidence::Proved,
        confidence: step.confidence,
        confidence_label: render_confidence(step.confidence, locale),
    })
}

fn ordered_args(rule: &CompiledRule, step: &Step) -> Vec<Expr> {
    let names = &rule.spec().explain_args;
    if names.is_empty() {
        return Vec::new();
    }
    let mut candidates = rule.match_bindings(&step.before, None);
    for arg in &step.args {
        if let Expr::Symbol(symbol) = arg {
            candidates.extend(rule.match_bindings(&step.before, Some(symbol)));
        }
    }
    let matched = candidates
        .into_iter()
        .find(|bindings| bindings.values().cloned().collect::<Vec<_>>() == step.args);
    let Some(bindings) = matched else {
        return step.args.clone();
    };
    let ordered: Vec<Expr> = names
        .iter()
        .filter_map(|name| bindings.get(name).cloned())
        .collect();
    if ordered.len() == names.len() {
        ordered
    } else {
        step.args.clone()
    }
}

fn render_alternative(
    catalog: &Catalog,
    registry: &RuleRegistry,
    alternative: &AlternativeSolution,
    locale: Locale,
) -> Result<AlternativeCard, StepsError> {
    Ok(AlternativeCard {
        method_id: alternative.method,
        method_label: catalog.render(method_key(alternative.method), &[], locale)?,
        steps: render_steps(catalog, registry, &alternative.steps, locale)?,
        answer: render_answer(&alternative.answer, locale),
    })
}

#[rustfmt::skip]
fn method_key(method: MethodId) -> &'static str {
    match method {
        MethodId::ArithmeticStandard => "method_arithmetic_standard",
        MethodId::LinearStandard => "method_linear_standard",
        MethodId::QuadraticFormula => "method_quadratic_formula",
        MethodId::QuadraticFactoring => "method_quadratic_factoring",
        MethodId::PolyStandard => "method_poly_standard",
        MethodId::PolyFactoring => "method_poly_factoring",
        MethodId::RationalStandard => "method_rational_standard",
        MethodId::PowersLogsStandard => "method_powers_logs_standard",
        MethodId::HigherPolyRationalRoots => "method_higher_poly_rational_roots",
        MethodId::RationalEqStandard => "method_rational_eq_standard",
        MethodId::RadicalEqIsolateSquare => "method_radical_eq_isolate_square",
        MethodId::ExponentialEqStandard => "method_exponential_eq_standard",
        MethodId::LogarithmicEqStandard => "method_logarithmic_eq_standard",
        MethodId::AbsoluteEqSplit => "method_absolute_eq_split",
        MethodId::ParametricStandard => "method_parametric_standard",
        MethodId::InequalityLinear => "method_inequality_linear",
        MethodId::InequalitySignChart => "method_inequality_sign_chart",
        MethodId::InequalityAbsSplit => "method_inequality_abs_split",
        MethodId::InequalityTranscendental => "method_inequality_transcendental",
        MethodId::InequalityParametric => "method_inequality_parametric",
        MethodId::SystemGaussian => "method_system_gaussian",
        MethodId::SystemSubstitution => "method_system_substitution",
        MethodId::SystemElimination => "method_system_elimination",
        MethodId::SystemCramer => "method_system_cramer",
        MethodId::SystemMatrixInverse => "method_system_matrix_inverse",
        MethodId::SystemParametric => "method_system_parametric",
        MethodId::TrigStandard => "method_trig_standard",
        MethodId::DerivStandard => "method_deriv_standard",
        MethodId::DerivHigherOrder => "method_deriv_higher_order",
        MethodId::LimitDirect => "method_limit_direct",
        MethodId::LimitAlgebraic => "method_limit_algebraic",
        MethodId::LimitLHopital => "method_limit_lhopital",
        MethodId::LimitTaylor => "method_limit_taylor",
        MethodId::IntegralTable => "method_integral_table",
        MethodId::IntegralSubstitution => "method_integral_substitution",
        MethodId::IntegralByParts => "method_integral_by_parts",
        MethodId::IntegralPartialFractions => "method_integral_partial_fractions",
        MethodId::IntegralDefinite => "method_integral_definite",
        MethodId::IntegralImproper => "method_integral_improper",
        MethodId::AreaSplitZeros => "method_area_split_zeros",
        _ => "method_arithmetic_standard",
    }
}

fn render_answer(answer: &Answer, locale: Locale) -> String {
    match answer {
        Answer::Expr(expr) => expr.to_string(),
        Answer::RootSet { roots, .. } => roots
            .iter()
            .map(|root| {
                if root.multiplicity > 1 {
                    match locale {
                        Locale::En => format!("{} (multiplicity {})", root.expr, root.multiplicity),
                        Locale::Ru => format!("{} (кратность {})", root.expr, root.multiplicity),
                    }
                } else {
                    root.expr.to_string()
                }
            })
            .collect::<Vec<_>>()
            .join(", "),
        Answer::NoSolution { .. } => match locale {
            Locale::En => "No real solution".to_owned(),
            Locale::Ru => "Действительных корней нет".to_owned(),
        },
        Answer::Identity(_) => match locale {
            Locale::En => "True for every value in the domain".to_owned(),
            Locale::Ru => "Верно при всех значениях из области определения".to_owned(),
        },
        Answer::IntervalSet { var, intervals } => format!(
            "{} ∈ {}",
            var,
            intervals
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ∪ ")
        ),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => render_system(assignments, free_vars, locale),
        Answer::Conditional { branches } => render_conditional(branches, locale),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => render_divergence(*kind, locale),
        _ => "Unsupported answer".to_owned(),
    }
}

fn render_divergence(kind: DivergenceKind, locale: Locale) -> String {
    match kind {
        DivergenceKind::PosInfinity => "+∞".to_owned(),
        DivergenceKind::NegInfinity => "-∞".to_owned(),
        DivergenceKind::DoesNotExist => match locale {
            Locale::En => "Does not exist".to_owned(),
            Locale::Ru => "Не существует".to_owned(),
        },
        _ => match locale {
            Locale::En => "Diverges".to_owned(),
            Locale::Ru => "Расходится".to_owned(),
        },
    }
}

fn render_confidence(confidence: Confidence, locale: Locale) -> String {
    match (confidence, locale) {
        (Confidence::Proved, Locale::En) => "Symbolically proved".to_owned(),
        (Confidence::Proved, Locale::Ru) => "Символически доказано".to_owned(),
        // Numeric confidence must never claim symbolic proof in either locale.
        (Confidence::Numeric, Locale::En) => "Numerically checked".to_owned(),
        (Confidence::Numeric, Locale::Ru) => "Проверено численно".to_owned(),
        (_, Locale::En) => "Unverified".to_owned(),
        (_, Locale::Ru) => "Не проверено".to_owned(),
    }
}

fn render_system(
    assignments: &BTreeMap<SymbolId, Expr>,
    free_vars: &[SymbolId],
    locale: Locale,
) -> String {
    let assigned = assignments
        .iter()
        .map(|(var, value)| format!("{var} = {value}"))
        .collect::<Vec<_>>();
    if free_vars.is_empty() {
        return assigned.join(", ");
    }
    let label = match locale {
        Locale::En => "free",
        Locale::Ru => "свободные",
    };
    let free = format!(
        "{label}: {}",
        free_vars
            .iter()
            .map(SymbolId::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    );
    if assigned.is_empty() {
        free
    } else {
        format!("{} ({free})", assigned.join(", "))
    }
}

fn render_conditional(branches: &[ConditionalBranch], locale: Locale) -> String {
    branches
        .iter()
        .map(|branch| {
            let answer = render_answer(&branch.answer, locale);
            if branch.condition.is_empty() {
                match locale {
                    Locale::En => format!("otherwise: {answer}"),
                    Locale::Ru => format!("иначе: {answer}"),
                }
            } else {
                match locale {
                    Locale::En => format!("if {}: {answer}", branch.condition),
                    Locale::Ru => format!("если {}: {answer}", branch.condition),
                }
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn render_domain(domain: &Domain, locale: Locale) -> String {
    let base = match (domain.base_set, locale) {
        (BaseSet::Real, Locale::En) => "real",
        (BaseSet::Real, Locale::Ru) => "действительные числа",
        (BaseSet::Integer, Locale::En) => "integer",
        (BaseSet::Integer, Locale::Ru) => "целые числа",
        (_, Locale::En) => "complex",
        (_, Locale::Ru) => "комплексные числа",
    };
    let constraints = domain
        .constraints
        .iter()
        .map(render_constraint)
        .collect::<Vec<_>>();
    if constraints.is_empty() {
        base.to_owned()
    } else {
        format!("{base}; {}", constraints.join("; "))
    }
}

fn render_constraint(constraint: &Constraint) -> String {
    match constraint {
        Constraint::NonZero(expr) => format!("{expr} != 0"),
        Constraint::NonNegative(expr) => format!("{expr} >= 0"),
        Constraint::Positive(expr) => format!("{expr} > 0"),
        Constraint::Negative(expr) => format!("{expr} < 0"),
        Constraint::Zero(expr) => format!("{expr} = 0"),
        _ => "constraint".to_owned(),
    }
}
