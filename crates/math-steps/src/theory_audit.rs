//! Verification audit harness for "Why?" theory cards.
use std::collections::BTreeMap;

use math_core::display_ast::expr_to_display;
use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{Expr, parse_protocol, solve_with_report, to_expr};

use crate::TextSpan;
use crate::theory::{TheoryCard, TheoryCatalog};

mod theory_audit_opts;
pub(crate) use theory_audit_opts::{duplicate_top_key, solve_conclusion};
use theory_audit_opts::{solve_for, verify_with};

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
        let id = card.rule_id.as_str();
        let rule = registry.get(id);
        match rule {
            Some(rule) => {
                let key = rule.spec().explain_key.as_str();
                if !arities.contains_key(key) {
                    errors.push(format!(
                        "theory card '{id}': missing explanation key '{key}'"
                    ));
                }
            }
            None if arities.contains_key(id) => {}
            None => {
                errors.push(format!("theory card '{id}': unknown rule id"));
                continue;
            }
        }
        if card.text_en == card.text_ru {
            errors.push(format!("theory card '{id}': prose locales match"));
        }
        if card.formula_spans_en.is_empty() {
            errors.push(format!("theory card '{id}': empty formula spans (en)"));
        }
        if card.formula_spans_ru.is_empty() {
            errors.push(format!("theory card '{id}': empty formula spans (ru)"));
        }
        match rule {
            Some(rule) => errors.extend(check_example(rule, card)),
            None => errors.extend(check_kernel_example(card)),
        }
    }
    errors
}

pub(crate) fn explanation_arities() -> Result<BTreeMap<String, usize>, String> {
    let parsed: BTreeMap<String, serde_json::Value> = serde_json::from_str(EXPLANATIONS_JSON)
        .map_err(|detail| format!("explanations failed to load: {detail}"))?;
    Ok(parsed
        .into_iter()
        .filter_map(|(key, value)| Some((key, value["arity"].as_u64()? as usize)))
        .collect())
}

fn parse(raw: &str) -> Result<Expr, String> {
    let node = parse_protocol(raw).map_err(|detail| format!("bad protocol: {detail}"))?;
    to_expr(&node).map_err(|detail| format!("bad expression: {detail}"))
}

fn check_example(rule: &CompiledRule, card: &TheoryCard) -> Vec<String> {
    if card.example_after_display.is_some() {
        check_transform(rule, card)
    } else {
        check_conclusion(card)
    }
}

fn check_transform(rule: &CompiledRule, card: &TheoryCard) -> Vec<String> {
    let id = card.rule_id.as_str();
    let (before, after) = match (parse(&card.example_before), parse(&card.example_after)) {
        (Ok(before), Ok(after)) => (before, after),
        (Err(detail), _) => return vec![format!("theory card '{id}': bad before: {detail}")],
        (_, Err(detail)) => return vec![format!("theory card '{id}': bad after: {detail}")],
    };
    if before == after || expr_to_display(&before) == expr_to_display(&after) {
        return vec![format!(
            "theory card '{id}': degenerate example before == after"
        )];
    }
    let mut symbols = before.free_symbols();
    let target = (symbols.len() == 1).then(|| symbols.pop_first()).flatten();
    if rule.pattern().is_some() {
        let rewritten = rule.rewrite_once(&before, target.as_ref(), &math_core::Domain::default());
        let hit = matches!(&rewritten, Ok(results) if results.iter().any(|item| item == &after));
        if !hit {
            return vec![format!(
                "theory card '{id}': rule does not rewrite before to after"
            )];
        }
    }
    let mut failure = String::from("no solver certificate");
    for solved in solve_for(rule, card, &before)
        .iter()
        .map(Some)
        .chain(std::iter::once(None))
    {
        match verify_with(rule, id, &before, &after, solved, &target) {
            Ok(()) => return Vec::new(),
            Err(detail) => failure = detail,
        }
    }
    vec![format!(
        "theory card '{id}': example does not verify: {failure}"
    )]
}

fn check_conclusion(card: &TheoryCard) -> Vec<String> {
    let id = card.rule_id.as_str();
    let before = match parse(&card.example_before) {
        Ok(before) => before,
        Err(detail) => return vec![format!("theory card '{id}': bad before: {detail}")],
    };
    let opts = match card.example_opts.clone().unwrap_or_default().to_opts() {
        Ok(opts) => opts,
        Err(detail) => return vec![format!("theory card '{id}': bad example options: {detail}")],
    };
    let verified = match solve_with_report(&before, &opts) {
        Ok((_, report)) => report.passed(),
        Err(detail) => {
            return vec![format!(
                "theory card '{id}': conclusion example solve failed: {detail:?}"
            )];
        }
    };
    if !verified {
        return vec![format!(
            "theory card '{id}': conclusion example solve did not verify"
        )];
    }
    let Some(before_display) = card.example_before_display.clone() else {
        return vec![format!("theory card '{id}': missing before display")];
    };
    let expected = vec![TextSpan::math(before_display)];
    let mut errors = Vec::new();
    if card.example_after_spans_en.is_empty() || card.example_after_spans_ru.is_empty() {
        errors.push(format!("theory card '{id}': empty conclusion answer spans"));
    }
    if card.example_after_spans_en == expected || card.example_after_spans_ru == expected {
        errors.push(format!(
            "theory card '{id}': conclusion answer spans match the problem"
        ));
    }
    if leaks_placeholder(&card.example_after_spans_en)
        || leaks_placeholder(&card.example_after_spans_ru)
    {
        errors.push(format!(
            "theory card '{id}': conclusion answer spans leak ARG"
        ));
    }
    if card.example_after == card.example_before {
        errors.push(format!(
            "theory card '{id}': conclusion example before == after"
        ));
    }
    errors
}

fn check_kernel_example(card: &TheoryCard) -> Vec<String> {
    let id = card.rule_id.as_str();
    let before = match parse(&card.example_before) {
        Ok(before) => before,
        Err(detail) => return vec![format!("theory card '{id}': bad before: {detail}")],
    };
    let mut errors = Vec::new();
    if card.example_after_display.is_some() {
        match parse(&card.example_after) {
            Ok(after) => {
                if before == after || expr_to_display(&before) == expr_to_display(&after) {
                    errors.push(format!(
                        "theory card '{id}': degenerate example before == after"
                    ));
                }
            }
            Err(detail) => errors.push(format!("theory card '{id}': bad after: {detail}")),
        }
    } else if card.example_after == card.example_before {
        errors.push(format!("theory card '{id}': example before == after"));
    }
    if card.example_after_spans_en.is_empty() || card.example_after_spans_ru.is_empty() {
        errors.push(format!("theory card '{id}': empty example answer spans"));
    }
    if leaks_placeholder(&card.example_after_spans_en)
        || leaks_placeholder(&card.example_after_spans_ru)
    {
        errors.push(format!("theory card '{id}': example answer spans leak ARG"));
    }
    errors
}

fn leaks_placeholder(spans: &[TextSpan]) -> bool {
    spans.iter().any(|span| match span {
        TextSpan::Text { text } => text.contains("ARG"),
        TextSpan::Math { .. } => false,
    })
}
