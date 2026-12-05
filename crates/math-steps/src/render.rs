//! Projection of verified solver output into localized didactic cards.

use std::collections::BTreeMap;

use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{
    AlternativeSolution, Answer, BaseSet, ConditionalBranch, Confidence, Constraint,
    DivergenceKind, Domain, Expr, Solution, Step, SymbolId, Unsupported,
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
    let method_label =
        catalog.render(&format!("method_{}", solution.method.as_str()), &[], locale)?;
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
        answer: render_answer(&solution.answer, catalog, locale, solution.confidence),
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
    let why = catalog.theory_card(rule_id).cloned().map(|mut card| {
        for (position, arg) in args.iter().enumerate().rev() {
            let placeholder = format!("ARG{}", position + 1);
            card.formula = card.formula.replace(&placeholder, &arg.to_string());
        }
        card
    });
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
        why,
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
        method_label: catalog.render(
            &format!("method_{}", alternative.method.as_str()),
            &[],
            locale,
        )?,
        steps: render_steps(catalog, registry, &alternative.steps, locale)?,
        answer: render_answer(&alternative.answer, catalog, locale, alternative.confidence),
    })
}

fn render_answer(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> String {
    match answer {
        Answer::Expr(expr) => expr.to_string(),
        Answer::RootSet { roots, .. } => roots
            .iter()
            .map(|root| {
                let suffix = match (root.multiplicity > 1, locale) {
                    (false, _) => String::new(),
                    (true, Locale::En) => format!(" (multiplicity {})", root.multiplicity),
                    (true, Locale::Ru) => format!(" (кратность {})", root.multiplicity),
                };
                format!("{}{suffix}", root.expr)
            })
            .collect::<Vec<_>>()
            .join(", "),
        Answer::NoSolution { .. } => {
            localized(locale, "No real solution", "Действительных корней нет")
        }
        Answer::Identity(_) => localized(
            locale,
            "True for every value in the domain",
            "Верно при всех значениях из области определения",
        ),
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
        Answer::Conditional { branches } => render_conditional(branches, catalog, locale),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => render_divergence(*kind, locale),
        other => crate::render_m4::render_answer_m4(other, catalog, locale, confidence)
            .unwrap_or_else(|| "Unsupported answer".to_owned()),
    }
}

fn render_divergence(kind: DivergenceKind, locale: Locale) -> String {
    match kind {
        DivergenceKind::PosInfinity => "+∞".to_owned(),
        DivergenceKind::NegInfinity => "-∞".to_owned(),
        DivergenceKind::DoesNotExist => localized(locale, "Does not exist", "Не существует"),
        _ => localized(locale, "Diverges", "Расходится"),
    }
}

fn localized(locale: Locale, en: &str, ru: &str) -> String {
    match locale {
        Locale::En => en.to_owned(),
        Locale::Ru => ru.to_owned(),
    }
}

fn render_confidence(confidence: Confidence, locale: Locale) -> String {
    match confidence {
        Confidence::Proved => localized(locale, "Symbolically proved", "Символически доказано"),
        // Numeric confidence must never claim symbolic proof in either locale.
        Confidence::Numeric => localized(locale, "Numerically checked", "Проверено численно"),
        _ => localized(locale, "Unverified", "Не проверено"),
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
    let label = localized(locale, "free", "свободные");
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

fn render_conditional(branches: &[ConditionalBranch], catalog: &Catalog, locale: Locale) -> String {
    let (when, otherwise) = match locale {
        Locale::En => ("if", "otherwise"),
        Locale::Ru => ("если", "иначе"),
    };
    branches
        .iter()
        .map(|branch| {
            let answer = render_answer(&branch.answer, catalog, locale, branch.confidence);
            if branch.condition.is_empty() {
                format!("{otherwise}: {answer}")
            } else {
                format!("{when} {}: {answer}", branch.condition)
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn render_domain(domain: &Domain, locale: Locale) -> String {
    let base = match domain.base_set {
        BaseSet::Real => localized(locale, "real", "действительные числа"),
        BaseSet::Integer => localized(locale, "integer", "целые числа"),
        _ => localized(locale, "complex", "комплексные числа"),
    };
    let constraints: Vec<_> = domain.constraints.iter().map(render_constraint).collect();
    if constraints.is_empty() {
        return base;
    }
    format!("{base}; {}", constraints.join("; "))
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

#[cfg(test)]
mod tests {
    use math_core::MethodId;

    use crate::{Locale, catalog::Catalog};

    #[test]
    fn every_method_id_has_en_and_ru_catalog_labels() {
        let catalog = Catalog::embedded_ref();
        assert!(catalog.is_ok(), "embedded catalog must load");
        let Ok(catalog) = catalog else {
            return;
        };
        for &method in MethodId::ALL {
            let key = format!("method_{}", method.as_str());
            for locale in [Locale::En, Locale::Ru] {
                let rendered = catalog.render(&key, &[], locale);
                assert!(
                    rendered.as_ref().is_ok_and(|text| !text.is_empty()),
                    "missing or empty catalog label for {key} ({locale:?})"
                );
            }
        }
    }
}
