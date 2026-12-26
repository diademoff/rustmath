//! Compile-time embedded explanation catalog.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use math_core::rules::CompiledRule;
use math_core::{Expr, Step, Unsupported};
use serde::Deserialize;

use crate::render_labels::Label;
use crate::{
    Locale, StepsError,
    theory::{TheoryCard, TheoryCatalog},
};

const CATALOG_JSON: &str = include_str!("../data/explanations.json");

static EMBEDDED_CATALOG: OnceLock<Result<Catalog, StepsError>> = OnceLock::new();

#[derive(Default, Deserialize)]
pub(crate) struct Translations {
    explanations: BTreeMap<String, String>,
    pub(crate) theory: BTreeMap<String, String>,
}

fn merge<T>(
    entries: &mut BTreeMap<String, T>,
    extra: BTreeMap<String, T>,
) -> Result<(), StepsError> {
    for (id, value) in extra {
        if entries.contains_key(&id) {
            return Err(StepsError::Catalog(format!("duplicate explanation: {id}")));
        }
        entries.insert(id, value);
    }
    Ok(())
}

fn translations(tag: &str, base: &str, sources: &[&str]) -> Result<Translations, StepsError> {
    let parse = |raw: &str| {
        serde_json::from_str::<Translations>(raw)
            .map_err(|error| StepsError::Catalog(format!("{tag}: {error}")))
    };
    let mut school = Translations::default();
    for source in sources {
        let extra = parse(source)?;
        merge(&mut school.explanations, extra.explanations)?;
        merge(&mut school.theory, extra.theory)?;
    }
    let mut data = parse(base)?;
    data.explanations.extend(school.explanations);
    data.theory.extend(school.theory);
    Ok(data)
}

impl Locale {
    pub(crate) fn translations(self) -> Result<&'static Translations, StepsError> {
        macro_rules! load {
            ($tag:literal) => {{
                static DATA: OnceLock<Result<Translations, StepsError>> = OnceLock::new();
                DATA.get_or_init(|| {
                    translations(
                        $tag,
                        include_str!(concat!("../data/locales/", $tag, ".json")),
                        &school_sources!($tag),
                    )
                })
                .as_ref()
                .map_err(Clone::clone)
            }};
        }
        match self {
            Self::Es => load!("es"),
            Self::Fr => load!("fr"),
            Self::De => load!("de"),
            Self::Ar => load!("ar"),
            Self::Zh => load!("zh-Hans"),
            Self::Pt => load!("pt-BR"),
            Self::En | Self::Ru => unreachable!("base locales use the original catalog"),
        }
    }
}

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
                let parse = |raw: &str| {
                    serde_json::from_str::<Self>(raw)
                        .map_err(|error| StepsError::Catalog(error.to_string()))
                };
                let mut school = BTreeMap::new();
                for source in school_sources!("explanations") {
                    merge(&mut school, parse(source)?.entries)?;
                }
                let mut catalog = parse(CATALOG_JSON)?;
                for (id, entry) in school {
                    if let Some(base) = catalog.entries.get(&id)
                        && base.arity != entry.arity
                    {
                        return Err(StepsError::Catalog(format!("school arity mismatch: {id}")));
                    }
                    catalog.entries.insert(id, entry);
                }
                Ok(catalog)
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
            _ => locale
                .translations()?
                .explanations
                .get(key)
                .ok_or_else(|| StepsError::MissingKey(key.to_owned()))?,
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
        let (arity, template) = self.template(key, locale)?;
        let mut text = strip_inline_math_markers(template);
        for index in (1..=arity).rev() {
            if let Some(value) = args.get(index - 1) {
                text = text.replace(&format!("ARG{index}"), &value.to_string());
            }
        }
        Ok(text)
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
    if let Some(specific) = specific_unsupported_message(err, locale) {
        return specific.to_owned();
    }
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

fn specific_unsupported_message(err: &Unsupported, locale: Locale) -> Option<&'static str> {
    match err {
        Unsupported::OutOfScope(reason) => match *reason {
            "division_by_zero" => Some(Label::DIVISION_ZERO.get(locale)),
            "expression_undefined_over_reals" => Some(Label::UNDEFINED_REAL.get(locale)),
            "singular_matrix" => Some(Label::SINGULAR_MATRIX.get(locale)),
            "non_elementary_integral" => Some(Label::INTEGRAL_SEARCH.get(locale)),
            "irreducible_high_degree_poly" => Some(Label::POLYNOMIAL_SEARCH.get(locale)),
            "method_problem_mismatch" => Some(Label::METHOD_MISMATCH.get(locale)),
            "prime_factor_domain" => Some(Label::PRIME_DOMAIN.get(locale)),
            "combinatorics_budget" => Some(Label::COMBINATORICS_DOMAIN.get(locale)),
            _ => None,
        },
        Unsupported::NeedsAssumption { reason, .. } => assumption_message(reason, locale),
        _ => None,
    }
}

fn assumption_message(reason: &str, locale: Locale) -> Option<&'static str> {
    match reason {
        "parametric_radical_requires_domain_assumption" => {
            Some(Label::RADICAL_PARAMETERS.get(locale))
        }
        "multiple_variables_specify_target" => Some(Label::SELECT_VARIABLE.get(locale)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{Locale, Unsupported, render_unsupported};
    use math_core::rules::RuleRegistry;
    use math_core::{Confidence, Expr, Obligation, RuleId, Step};

    fn placeholders(text: &str) -> Vec<&str> {
        let mut tokens = Vec::new();
        for (start, _) in text.match_indices("ARG") {
            let digits = text[start + 3..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count();
            if digits > 0 {
                tokens.push(&text[start..start + 3 + digits]);
            }
        }
        for block in text.split("[[").skip(1) {
            assert!(block.contains("]]"), "unclosed inline math in {text}");
            tokens.push(block.split("]]").next().unwrap_or_default());
        }
        assert_eq!(text.matches("[[").count(), text.matches("]]").count());
        tokens.sort_unstable();
        tokens
    }

    #[test]
    fn translations_cover_exact_keys_and_preserve_placeholders() -> Result<(), crate::StepsError> {
        let catalog = super::Catalog::embedded_ref()?;
        let theory = crate::TheoryCatalog::builtin();
        for locale in [
            Locale::Es,
            Locale::Fr,
            Locale::De,
            Locale::Ar,
            Locale::Zh,
            Locale::Pt,
        ] {
            let data = locale.translations()?;
            assert_eq!(data.explanations.len(), catalog.entries.len(), "{locale:?}");
            assert_eq!(data.theory.len(), theory.len(), "{locale:?}");
            for (key, entry) in &catalog.entries {
                let text = &data.explanations[key];
                assert!(!text.trim().is_empty(), "{locale:?} {key}");
                assert_eq!(
                    placeholders(text),
                    placeholders(&entry.templates.default),
                    "{locale:?} {key}"
                );
            }
            for (id, card) in theory.iter() {
                let text = &data.theory[id];
                assert!(!text.trim().is_empty(), "{locale:?} {id}");
                assert_eq!(
                    placeholders(text),
                    placeholders(&card.text_en),
                    "{locale:?} {id}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn unsupported_search_is_not_a_nonexistence_proof() {
        for reason in ["irreducible_high_degree_poly", "non_elementary_integral"] {
            let err = Unsupported::OutOfScope(reason);
            assert!(render_unsupported(&err, Locale::En).contains("could not"));
            assert!(render_unsupported(&err, Locale::Ru).contains("не удалось"));
        }
        let err = Unsupported::OutOfScope("non_elementary_integral");
        assert!(!render_unsupported(&err, Locale::En).contains("rewriting"));
        assert!(!render_unsupported(&err, Locale::Ru).contains("преобразовать"));
    }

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
