//! Verification audit harness for "Why?" theory cards.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use math_core::rules::{CompiledRule, ObligationKind, Pattern, RuleRegistry, eval_require};
use math_core::verify::{VerificationContext, fixtures, verify_step};
use math_core::{
    Confidence, Domain, Expr, InjectiveKind, MatrixCheckKind, Obligation, OdeForm, Opts,
    SeriesCheckKind, Solution, SymbolId, parse_protocol, solve, to_expr,
};
use serde::Deserialize;

use crate::theory::{TheoryCard, TheoryCatalog};

const EXPLANATIONS_JSON: &str = include_str!("../data/explanations.json");

/// Audits all loaded theory cards against the built-in rules and verifier.
#[must_use]
pub fn audit_theory_cards(catalog: &TheoryCatalog, require_complete: bool) -> Vec<String> {
    let (registry, arities) = match (RuleRegistry::builtin(), explanation_arities()) {
        (Ok(registry), Ok(arities)) => (registry, arities),
        (Err(detail), _) => return vec![format!("registry failed: {detail}")],
        (_, Err(detail)) => return vec![detail],
    };
    let mut errors = Vec::new();
    if require_complete {
        for rule in registry.rules() {
            if catalog.get(rule.id()).is_none() {
                errors.push(format!("missing theory card for rule '{}'", rule.id()));
            }
        }
    }
    for card in catalog.cards.values() {
        check_card(card, &registry, &arities, &mut errors);
    }
    errors
}

fn check_card(
    card: &TheoryCard,
    registry: &RuleRegistry,
    arities: &BTreeMap<String, usize>,
    errors: &mut Vec<String>,
) {
    let id = card.rule_id.as_str();
    let Some(rule) = registry.get(id) else {
        errors.push(format!("theory card '{id}': unknown rule id"));
        return;
    };
    let key = rule.spec().explain_key.as_str();
    if let Some(arity) = arities.get(key) {
        if let Some(detail) = formula_refs_error(id, &card.formula, *arity) {
            errors.push(detail);
        }
    } else {
        errors.push(format!(
            "theory card '{id}': missing explanation key '{key}'"
        ));
    }
    for (locale, text) in [("English", &card.text_en), ("Russian", &card.text_ru)] {
        if text.trim().is_empty() {
            errors.push(format!("theory card '{id}': empty {locale} prose"));
        }
    }
    if !card.text_en.trim().is_empty() && card.text_en == card.text_ru {
        errors.push(format!(
            "theory card '{id}': English and Russian prose match"
        ));
    }
    errors.extend(check_example(rule, card));
}

pub(crate) fn explanation_arities() -> Result<BTreeMap<String, usize>, String> {
    #[derive(Deserialize)]
    struct Arity {
        arity: usize,
    }
    let parsed: BTreeMap<String, Arity> = serde_json::from_str(EXPLANATIONS_JSON)
        .map_err(|detail| format!("explanations failed to load: {detail}"))?;
    Ok(parsed.into_iter().map(|(k, v)| (k, v.arity)).collect())
}

fn placeholders(text: &str) -> Vec<usize> {
    let mut found = Vec::new();
    for (index, _) in text.match_indices("ARG") {
        let digits: String = text[index + 3..]
            .chars()
            .take_while(char::is_ascii_digit)
            .collect();
        if !digits.is_empty()
            && let Ok(n) = digits.parse::<usize>()
        {
            found.push(n);
        }
    }
    found
}

pub(crate) fn formula_refs_error(id: &str, formula: &str, arity: usize) -> Option<String> {
    let refs = placeholders(formula);
    if refs.contains(&0) {
        return Some(format!("theory card '{id}': invalid ARG0 in formula"));
    }
    let mut distinct = refs;
    distinct.sort_unstable();
    distinct.dedup();
    let expected: Vec<usize> = (1..=arity).collect();
    if distinct == expected {
        None
    } else {
        Some(format!(
            "theory card '{id}': formula uses {distinct:?}, arity needs {expected:?}"
        ))
    }
}

fn parse_expr(raw: &str) -> Result<Expr, String> {
    let node = parse_protocol(raw).map_err(|detail| format!("bad protocol: {detail}"))?;
    to_expr(&node).map_err(|detail| format!("bad expression: {detail}"))
}

fn check_example(rule: &CompiledRule, card: &TheoryCard) -> Vec<String> {
    let id = card.rule_id.as_str();
    let before = match parse_expr(&card.example_before) {
        Ok(expr) => expr,
        Err(detail) => return vec![format!("theory card '{id}': bad before: {detail}")],
    };
    let after = match parse_expr(&card.example_after) {
        Ok(expr) => expr,
        Err(detail) => return vec![format!("theory card '{id}': bad after: {detail}")],
    };
    if rule.pattern().is_some()
        && let Err(detail) = check_rewrite(rule, &before, &after)
    {
        return vec![format!("theory card '{id}': {detail}")];
    }
    let domain = Domain::default();
    let target = single_symbol(&before);
    let env = rule
        .match_bindings(&before, target.as_ref())
        .into_iter()
        .find(|cand| matches!(eval_require(&rule.spec().require, cand, &domain), Ok(true)))
        .unwrap_or_default();
    let solved = match rule.spec().obligation.kind {
        ObligationKind::RootIsolation => {
            Some(solve(&before, &Opts::new()).map_err(|detail| format!("solver: {detail:?}")))
        }
        _ => None,
    };
    match verify_with(rule, id, &before, &after, &domain, &env, &solved) {
        Ok(()) => Vec::new(),
        Err(detail) => vec![format!(
            "theory card '{id}': example does not verify: {detail}"
        )],
    }
}

fn single_symbol(expr: &Expr) -> Option<SymbolId> {
    let mut symbols = expr.free_symbols();
    (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
}

fn check_rewrite(rule: &CompiledRule, before: &Expr, after: &Expr) -> Result<(), String> {
    let domain = Domain::default();
    match rule.rewrite_once(before, single_symbol(before).as_ref(), &domain) {
        Err(detail) => Err(format!("rule match failed: {detail}")),
        Ok(results) if results.iter().any(|item| item == after) => Ok(()),
        Ok(_) => Err(String::from("rule does not rewrite before to after")),
    }
}

fn verify_with(
    rule: &CompiledRule,
    id: &str,
    before: &Expr,
    after: &Expr,
    domain: &Domain,
    env: &BTreeMap<String, Expr>,
    solved: &Option<Result<Solution, String>>,
) -> Result<(), String> {
    let obligation = obligation_for(rule, env)?;
    let (active, answer) = match solved {
        Some(Ok(solution)) => (&solution.domain, Some(&solution.answer)),
        Some(Err(detail)) => return Err(detail.clone()),
        None => (domain, None),
    };
    if matches!(obligation, Obligation::RootIsolation { .. }) && after != before {
        return Err(String::from(
            "root-isolation examples must replay the solved equation verbatim",
        ));
    }
    let target = single_symbol(before);
    let context = VerificationContext {
        original_problem: before,
        target_var: target.as_ref(),
        target_vars: &[],
        active_domain: active,
        answer,
    };
    let step = fixtures::step(id, before.clone(), after.clone(), obligation);
    let report = verify_step(&context, &step, 0);
    if report.failure.is_none() && report.confidence == Some(Confidence::Proved) {
        Ok(())
    } else {
        Err(format!("verify_step failed: {:?}", report.failure))
    }
}

fn template_value(template: &Option<String>, env: &BTreeMap<String, Expr>) -> Option<Expr> {
    Pattern::parse(template.as_deref()?)
        .ok()?
        .instantiate(env)
        .ok()
}

fn simple_obligation(kind: ObligationKind) -> Option<Obligation> {
    use ObligationKind as K;
    Some(match kind {
        K::ExprIdentity => Obligation::ExprIdentity,
        K::EqAddSub => Obligation::EqAddSub,
        K::Substitution => Obligation::Substitution,
        K::NoSolutionProof => Obligation::NoSolutionProof,
        K::IdentityProof => Obligation::IdentityProof,
        K::ImplicationStep => Obligation::ImplicationStep,
        K::IntervalSignProof => Obligation::IntervalSignProof,
        K::ParametricCaseSplit => Obligation::ParametricCaseSplit,
        K::SystemEquivStep => Obligation::SystemEquivStep,
        K::SystemSubstitution => Obligation::SystemSubstitution,
        K::DerivativeCheck => Obligation::DerivativeCheck,
        K::AntiderivativeCheck => Obligation::AntiderivativeCheck,
        K::LimitCheck => Obligation::LimitCheck,
        K::DefiniteIntegralCheck => Obligation::DefiniteIntegralCheck,
        K::AreaCheck => Obligation::AreaCheck,
        K::CombinatoricsCheck => Obligation::CombinatoricsCheck,
        K::ConicCheck => Obligation::ConicCheck,
        K::FunctionAnalysisCheck => Obligation::FunctionAnalysisCheck,
        _ => return None,
    })
}

fn obligation_for(rule: &CompiledRule, env: &BTreeMap<String, Expr>) -> Result<Obligation, String> {
    use ObligationKind as K;
    let spec = &rule.spec().obligation;
    if let Some(simple) = simple_obligation(spec.kind) {
        return Ok(simple);
    }
    let id = rule.id();
    let bad = |what: &str| format!("theory card '{id}': bad {what}");
    let value = |template: &Option<String>| template_value(template, env);
    let degree = value(&spec.degree).and_then(|expr| match expr {
        Expr::Int(number) => number.to_i64().and_then(|n| u8::try_from(n).ok()),
        _ => None,
    });
    match spec.kind {
        K::EqScale => Ok(Obligation::EqScale {
            factor: value(&spec.factor).ok_or_else(|| bad("scale factor"))?,
        }),
        K::RootIsolation => Ok(Obligation::RootIsolation {
            degree: degree.ok_or_else(|| bad("degree"))?,
        }),
        K::InequalityPreserved => Ok(Obligation::InequalityPreserved {
            scale: match &spec.scale {
                None => None,
                Some(_) => Some(value(&spec.scale).ok_or_else(|| bad("scale"))?),
            },
            flipped: spec.flipped.unwrap_or(false),
        }),
        K::ApplyInjective => Ok(Obligation::ApplyInjective {
            kind: parse_injective(&spec.injective).ok_or_else(|| bad("injective kind"))?,
        }),
        K::DomainFilter => Ok(Obligation::DomainFilter {
            discarded: Vec::new(),
        }),
        K::ComplexIdentity => Ok(Obligation::ComplexIdentity {
            check_polar: spec.check_polar.unwrap_or(false),
        }),
        K::MatrixCheck => Ok(Obligation::MatrixCheck {
            kind: parse_matrix_kind(&spec.matrix_kind),
        }),
        K::SeriesCheck => Ok(Obligation::SeriesCheck {
            kind: parse_series_kind(&spec.series_kind),
        }),
        K::OdeCheck => Ok(Obligation::OdeCheck {
            form: parse_ode_form(&spec.ode_form),
        }),
        _ => Err(format!("theory card '{id}': unknown obligation kind")),
    }
}

fn parse_injective(name: &Option<String>) -> Option<InjectiveKind> {
    match name.as_deref()? {
        "exp_same_base" => Some(InjectiveKind::ExpSameBase),
        "exp_take_log" => Some(InjectiveKind::ExpTakeLog),
        "log_same_base" => Some(InjectiveKind::LogSameBase),
        "log_lift" => Some(InjectiveKind::LogLift),
        "odd_root" => Some(InjectiveKind::OddRoot),
        _ => None,
    }
}

fn parse_matrix_kind(name: &Option<String>) -> MatrixCheckKind {
    match name.as_deref().unwrap_or_default() {
        "determinant" => MatrixCheckKind::Determinant,
        "inverse" => MatrixCheckKind::Inverse,
        "rank" => MatrixCheckKind::Rank,
        "eigen" => MatrixCheckKind::Eigen,
        "vector_dot" => MatrixCheckKind::VectorDot,
        "vector_cross" => MatrixCheckKind::VectorCross,
        "vector_norm" => MatrixCheckKind::VectorNorm,
        _ => MatrixCheckKind::Arithmetic,
    }
}

fn parse_series_kind(name: &Option<String>) -> SeriesCheckKind {
    match name.as_deref().unwrap_or_default() {
        "telescoping" => SeriesCheckKind::Telescoping,
        "geometric_sum" => SeriesCheckKind::GeometricSum,
        "convergence_test" => SeriesCheckKind::ConvergenceTest,
        "power_radius_and_interval" => SeriesCheckKind::PowerRadiusAndInterval,
        _ => SeriesCheckKind::FiniteDirect,
    }
}

fn parse_ode_form(name: &Option<String>) -> OdeForm {
    match name.as_deref().unwrap_or_default() {
        "implicit" => OdeForm::Implicit,
        "particular" => OdeForm::Particular,
        _ => OdeForm::Explicit,
    }
}
