//! Compile-time embedded RU/EN explanation catalog.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use math_core::rules::CompiledRule;
use math_core::{Expr, Step, Unsupported};
use serde::Deserialize;

use crate::{
    Locale, StepsError,
    theory::{TheoryCard, TheoryCatalog},
};

const CATALOG_JSON: &str = include_str!("../data/explanations.json");

static EMBEDDED_CATALOG: OnceLock<Result<Catalog, StepsError>> = OnceLock::new();

/// Fully embedded explanation catalog loaded from JSON.
#[derive(Clone, Debug, Deserialize)]
#[serde(transparent)]
pub struct Catalog {
    entries: BTreeMap<String, Entry>,
}

#[derive(Clone, Debug, Deserialize)]
struct Entry {
    arity: usize,
    templates: Templates,
}

#[derive(Clone, Debug, Deserialize)]
struct Templates {
    default: String,
    ru: String,
}

impl Catalog {
    /// Parses the embedded catalog. This never touches the filesystem.
    ///
    /// # Errors
    ///
    /// Returns [`StepsError::Catalog`] when the embedded JSON is malformed.
    pub fn embedded() -> Result<Self, StepsError> {
        Self::embedded_ref().cloned()
    }

    /// Returns the cached embedded catalog.
    ///
    /// # Errors
    ///
    /// Returns a clone of [`StepsError::Catalog`] when the JSON is malformed.
    pub fn embedded_ref() -> Result<&'static Self, StepsError> {
        EMBEDDED_CATALOG
            .get_or_init(|| {
                serde_json::from_str(CATALOG_JSON)
                    .map_err(|error| StepsError::Catalog(error.to_string()))
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Looks up the theory card for one rule when the embedded set has it.
    #[must_use]
    pub fn theory_card(&self, rule_id: &str) -> Option<&TheoryCard> {
        TheoryCatalog::builtin().get(rule_id)
    }

    /// Resolves the most specific theory card for `(rule_id, explain_key)`.
    #[must_use]
    pub fn theory_card_for(&self, rule_id: &str, explain_key: &str) -> Option<&TheoryCard> {
        let builtin = TheoryCatalog::builtin();
        builtin.get(rule_id).or_else(|| builtin.get(explain_key))
    }

    /// Returns the arity and raw template for one key and locale.
    ///
    /// # Errors
    ///
    /// Returns [`StepsError::MissingKey`] when the key is not in the catalog.
    pub(crate) fn template(&self, key: &str, locale: Locale) -> Result<(usize, &str), StepsError> {
        let entry = self
            .entries
            .get(key)
            .ok_or_else(|| StepsError::MissingKey(key.to_owned()))?;
        let template = match locale {
            Locale::En => &entry.templates.default,
            Locale::Ru => &entry.templates.ru,
        };
        Ok((entry.arity, template.as_str()))
    }

    /// Renders one template, substituting positional `ARGn` placeholders.
    ///
    /// # Errors
    ///
    /// Returns [`StepsError::MissingKey`] when the key is not in the catalog.
    pub fn render(
        &self,
        key: &str,
        args: &[math_core::Expr],
        locale: Locale,
    ) -> Result<String, StepsError> {
        let entry = self
            .entries
            .get(key)
            .ok_or_else(|| StepsError::MissingKey(key.to_owned()))?;
        Ok(entry.render(args, locale))
    }
}

impl Entry {
    fn render(&self, args: &[math_core::Expr], locale: Locale) -> String {
        let template = match locale {
            Locale::En => &self.templates.default,
            Locale::Ru => &self.templates.ru,
        };
        let mut text = strip_inline_math_markers(template);
        for index in (1..=self.arity).rev() {
            if let Some(value) = args.get(index - 1) {
                text = text.replace(&format!("ARG{index}"), &value.to_string());
            }
        }
        text
    }
}

/// Replaces inline `[[proto]]` math blocks with human-readable expression text.
fn strip_inline_math_markers(template: &str) -> String {
    if !template.contains("[[") {
        return template.to_owned();
    }
    let mut out = String::with_capacity(template.len());
    let mut rest = template;
    while let Some(start) = rest.find("[[") {
        out.push_str(&rest[..start]);
        let after = &rest[start + 2..];
        let Some(end) = after.find("]]") else {
            out.push_str(&rest[start..]);
            return out;
        };
        let proto = &after[..end];
        let rendered = math_core::parse_protocol(proto)
            .ok()
            .and_then(|node| math_core::to_expr(&node).ok())
            .map_or_else(|| proto.to_owned(), |expr| expr.to_string());
        out.push_str(&rendered);
        rest = &after[end + 2..];
    }
    out.push_str(rest);
    out
}

/// Orders step arguments to match the rule's declared explanation arguments.
pub(crate) fn ordered_args(rule: &CompiledRule, step: &Step) -> Vec<Expr> {
    let names = &rule.spec().explain_args;
    if rule.spec().kernel.is_some() {
        return step.args[..names.len().min(step.args.len())].to_vec();
    }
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

#[cfg(test)]
mod tests {
    use math_core::rules::RuleRegistry;
    use math_core::{Confidence, Expr, Obligation, RuleId, Step};

    #[test]
    fn kernel_rule_arguments_are_truncated_to_explain_args() {
        let Ok(registry) = RuleRegistry::builtin_ref() else {
            return;
        };
        let Some(rule) = registry.get("quad_zero_product") else {
            return;
        };
        assert!(rule.spec().kernel.is_some());
        let step = Step::transform(
            RuleId::new("quad_zero_product"),
            Expr::int(1),
            Expr::int(1),
            Obligation::Substitution,
            Confidence::Proved,
            vec![Expr::int(1), Expr::int(2)],
        );
        assert!(super::ordered_args(rule, &step).is_empty());
    }
}
