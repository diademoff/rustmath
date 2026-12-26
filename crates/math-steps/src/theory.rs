//! Theory ("Why?") cards: schema, compile-time loader, and lookup catalog.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::sync::OnceLock;

use math_core::display_ast::{DisplayNode, expr_to_display};
use math_core::{AnalysisMode, Expr, MethodId, Opts, SymbolId, parse_protocol, to_expr};
use serde::{Deserialize, Serialize};

use crate::card::{Locale, TextSpan};
pub use crate::theory_audit::audit_theory_cards;
use crate::theory_audit::{duplicate_top_key, solve_conclusion};

const CARDS_JSON: &str = include_str!("../data/theory_cards.json");
const KERNEL_CARDS_JSON: &str = include_str!("../data/theory_cards_kernels.json");
static BUILTIN_CARDS: OnceLock<TheoryCatalog> = OnceLock::new();

/// Keyboard-protocol before/after micro-example attached to a theory card.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryExample {
    pub before: String,
    pub after: String,
}

/// Solver options needed to reproduce one theory-card example.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryExampleOpts {
    #[serde(default)]
    pub area_mode: bool,
    #[serde(default)]
    pub allow_complex: bool,
    #[serde(default)]
    pub analysis_mode: Option<String>,
    #[serde(default)]
    pub deriv_order: Option<u8>,
    #[serde(default)]
    pub method: Option<String>,
    #[serde(default)]
    pub target_var: Option<String>,
    #[serde(default)]
    pub system_vars: Option<Vec<String>>,
}

impl TheoryExampleOpts {
    pub(crate) fn to_opts(&self) -> Result<Opts, String> {
        let mut opts = Opts::new();
        if self.area_mode {
            opts = opts.with_area_mode(true);
        }
        if self.allow_complex {
            opts = opts.with_allow_complex(true);
        }
        if let Some(mode) = &self.analysis_mode {
            opts = opts.with_analysis_mode(match mode.as_str() {
                "conic" | "conic_section" => AnalysisMode::ConicSection,
                "function" | "function_properties" => AnalysisMode::FunctionProperties,
                "polar" | "complex_polar" => AnalysisMode::ComplexPolar,
                other => return Err(format!("unknown analysis mode '{other}'")),
            });
        }
        if let Some(order) = self.deriv_order {
            opts = opts.with_deriv_order(order);
        }
        if let Some(method) = &self.method {
            let method = MethodId::from_str_name(method)
                .ok_or_else(|| format!("unknown method '{method}'"))?;
            opts = opts.with_method(method);
        }
        if let Some(var) = &self.target_var {
            opts = opts.with_target_var(SymbolId::new(var.clone()));
        }
        if let Some(vars) = &self.system_vars {
            opts = opts.with_system_vars(vars.iter().map(SymbolId::new).collect());
        }
        Ok(opts)
    }
}

/// Verified didactic theory card attached to one built-in rule.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryCard {
    pub rule_id: String,
    pub formula: String,
    pub text_en: String,
    pub text_ru: String,
    #[serde(default)]
    pub text_spans_en: Vec<TextSpan>,
    #[serde(default)]
    pub text_spans_ru: Vec<TextSpan>,
    #[serde(default)]
    pub formula_spans_en: Vec<TextSpan>,
    #[serde(default)]
    pub formula_spans_ru: Vec<TextSpan>,
    pub example_before: String,
    pub example_after: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub example_before_display: Option<DisplayNode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub example_after_display: Option<DisplayNode>,
    #[serde(default)]
    pub example_after_spans_en: Vec<TextSpan>,
    #[serde(default)]
    pub example_after_spans_ru: Vec<TextSpan>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub example_opts: Option<TheoryExampleOpts>,
}

impl TheoryCard {
    /// Localized prose for the rule.
    #[must_use]
    pub fn explanation(&self, locale: Locale) -> &str {
        match locale {
            Locale::En => &self.text_en,
            Locale::Ru => &self.text_ru,
            _ => locale
                .translations()
                .ok()
                .and_then(|data| data.theory.get(&self.rule_id))
                .unwrap_or(&self.text_en),
        }
    }

    /// Rich prose when provided, otherwise the translated paragraph.
    #[must_use]
    pub fn explanation_spans(&self, locale: Locale) -> Vec<TextSpan> {
        match locale {
            Locale::En => self.text_spans_en.clone(),
            Locale::Ru => self.text_spans_ru.clone(),
            _ => self
                .rich_explanation(locale)
                .unwrap_or_else(|| vec![TextSpan::text(self.explanation(locale))]),
        }
    }

    fn rich_explanation(&self, locale: Locale) -> Option<Vec<TextSpan>> {
        let template = translated_span(&self.rule_id, locale)?;
        let mut math = self
            .text_spans_en
            .iter()
            .filter(|s| matches!(s, TextSpan::Math { .. }));
        let mut spans = Vec::with_capacity(self.text_spans_en.len());
        // Each {} inserts the next original display tree, never reparsed text.
        for (index, prose) in template.split("{}").enumerate() {
            if index > 0 {
                spans.push(math.next()?.clone());
            }
            if !prose.is_empty() {
                spans.push(TextSpan::text(prose));
            }
        }
        math.next().is_none().then_some(spans)
    }

    /// Generic formula with localized connective text.
    #[must_use]
    pub fn formula_spans(&self, locale: Locale) -> Vec<TextSpan> {
        localized_spans(locale, &self.formula_spans_en, &self.formula_spans_ru)
    }

    /// Worked example conclusion with localized connective text.
    #[must_use]
    pub fn example_after_spans(&self, locale: Locale) -> Vec<TextSpan> {
        localized_spans(
            locale,
            &self.example_after_spans_en,
            &self.example_after_spans_ru,
        )
    }
}

fn span_translations() -> &'static BTreeMap<String, [String; 6]> {
    static DATA: OnceLock<BTreeMap<String, [String; 6]>> = OnceLock::new();
    DATA.get_or_init(|| {
        serde_json::from_str(include_str!("../data/theory_spans.json")).unwrap_or_default()
    })
}

fn translated_span(key: &str, locale: Locale) -> Option<&'static str> {
    let column = match locale {
        Locale::En | Locale::Ru => return None,
        Locale::Es => 0,
        Locale::Fr => 1,
        Locale::De => 2,
        Locale::Ar => 3,
        Locale::Zh => 4,
        Locale::Pt => 5,
    };
    Some(&span_translations().get(key)?[column])
}

fn localized_spans(locale: Locale, en: &[TextSpan], ru: &[TextSpan]) -> Vec<TextSpan> {
    match locale {
        Locale::En => return en.to_vec(),
        Locale::Ru => return ru.to_vec(),
        _ => {}
    }
    let mut spans = en.to_vec();
    for span in &mut spans {
        if let TextSpan::Text { text } = span
            && let Some(translated) = translated_span(text, locale)
        {
            translated.clone_into(text);
        }
    }
    spans
}

#[test]
fn all_formula_and_example_prose_has_translations() {
    let words = |c: char| !c.is_ascii_alphabetic();
    for (id, card) in TheoryCatalog::builtin().iter() {
        for span in card
            .formula_spans_en
            .iter()
            .chain(&card.example_after_spans_en)
        {
            if let TextSpan::Text { text } = span
                && text.split(words).any(|word| word.len() > 1)
            {
                assert!(
                    span_translations()
                        .get(text)
                        .is_some_and(|row| row.iter().all(|value| !value.trim().is_empty())),
                    "{id}: {text:?}"
                );
            }
        }
    }
}

/// Strict validation or deserialization error for a theory-card catalog.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryCardError {
    pub message: String,
}

impl TheoryCardError {
    pub(crate) fn new(message: String) -> Self {
        Self { message }
    }
}

#[derive(Deserialize)]
struct RawText {
    en: String,
    ru: String,
}

#[derive(Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
enum RawSpan {
    Text { text: String },
    Math { proto: String },
}

#[derive(Deserialize)]
struct RawExample {
    before: String,
    #[serde(default)]
    after: Option<String>,
    #[serde(default)]
    opts: Option<TheoryExampleOpts>,
}

#[derive(Deserialize)]
struct RawCard {
    formula: String,
    text: RawText,
    example: RawExample,
    #[serde(default)]
    formula_spans_en: Option<Vec<RawSpan>>,
    #[serde(default)]
    formula_spans_ru: Option<Vec<RawSpan>>,
    #[serde(default)]
    text_spans_en: Option<Vec<RawSpan>>,
    #[serde(default)]
    text_spans_ru: Option<Vec<RawSpan>>,
    #[serde(default)]
    example_after_spans_en: Option<Vec<RawSpan>>,
    #[serde(default)]
    example_after_spans_ru: Option<Vec<RawSpan>>,
}

impl RawCard {
    fn into_card(self, id: &str) -> Result<TheoryCard, TheoryCardError> {
        validate_prose(id, &self.formula, &self.text.en, &self.text.ru)?;
        let before_expr = parse_expr(id, "before", &self.example.before)?;
        let before_display = if id == "vector_dot_expand" {
            crate::render_matrix::component_sum(&before_expr)
        } else {
            expr_to_display(&before_expr)
        };
        let parsed_opts = self
            .example
            .opts
            .clone()
            .unwrap_or_default()
            .to_opts()
            .map_err(|detail| {
                TheoryCardError::new(format!("theory card '{id}': bad example options: {detail}"))
            })?;
        let (example_after, after_display, default_en, default_ru) =
            resolve_example_after(id, self.example.after, &before_expr, &parsed_opts)?;
        let after_en = resolve_optional_spans(id, self.example_after_spans_en, default_en)?;
        let after_ru = resolve_optional_spans(id, self.example_after_spans_ru, default_ru)?;
        Ok(TheoryCard {
            rule_id: id.to_owned(),
            text_spans_en: parse_spans(id, self.text_spans_en, &self.text.en)?,
            text_spans_ru: parse_spans(id, self.text_spans_ru, &self.text.ru)?,
            formula_spans_en: parse_spans(id, self.formula_spans_en, &self.formula)?,
            formula_spans_ru: parse_spans(id, self.formula_spans_ru, &self.formula)?,
            formula: self.formula,
            text_en: self.text.en,
            text_ru: self.text.ru,
            example_before: self.example.before,
            example_after,
            example_before_display: Some(before_display),
            example_after_display: after_display,
            example_after_spans_en: after_en,
            example_after_spans_ru: after_ru,
            example_opts: self.example.opts,
        })
    }
}

type ExampleAfter = (String, Option<DisplayNode>, Vec<TextSpan>, Vec<TextSpan>);

fn resolve_example_after(
    id: &str,
    after: Option<String>,
    before_expr: &Expr,
    parsed_opts: &Opts,
) -> Result<ExampleAfter, TheoryCardError> {
    match after {
        Some(proto) => {
            let after_expr = parse_expr(id, "after", &proto)?;
            let display = expr_to_display(&after_expr);
            let span = TextSpan::math(display.clone());
            Ok((proto, Some(display), vec![span.clone()], vec![span]))
        }
        None => solve_conclusion(id, before_expr, parsed_opts),
    }
}

fn resolve_optional_spans(
    id: &str,
    raw: Option<Vec<RawSpan>>,
    fallback: Vec<TextSpan>,
) -> Result<Vec<TextSpan>, TheoryCardError> {
    match raw {
        Some(spans) => parse_spans(id, Some(spans), ""),
        None => Ok(fallback),
    }
}

fn validate_prose(
    id: &str,
    formula: &str,
    text_en: &str,
    text_ru: &str,
) -> Result<(), TheoryCardError> {
    if text_en.trim().is_empty() {
        return Err(TheoryCardError::new(format!(
            "theory card '{id}': empty English prose"
        )));
    }
    if text_ru.trim().is_empty() {
        return Err(TheoryCardError::new(format!(
            "theory card '{id}': empty Russian prose"
        )));
    }
    reject_placeholders(id, "formula", formula)?;
    reject_placeholders(id, "English prose", text_en)?;
    reject_placeholders(id, "Russian prose", text_ru)
}

fn parse_expr(id: &str, what: &str, raw: &str) -> Result<Expr, TheoryCardError> {
    let node = parse_protocol(raw).map_err(|detail| {
        TheoryCardError::new(format!("theory card '{id}': bad {what}: {detail}"))
    })?;
    to_expr(&node)
        .map_err(|detail| TheoryCardError::new(format!("theory card '{id}': bad {what}: {detail}")))
}

fn parse_spans(
    id: &str,
    raw: Option<Vec<RawSpan>>,
    formula: &str,
) -> Result<Vec<TextSpan>, TheoryCardError> {
    let Some(raw) = raw else {
        return Ok(vec![TextSpan::text(formula)]);
    };
    raw.into_iter()
        .map(|span| match span {
            RawSpan::Text { text } => Ok(TextSpan::text(text)),
            RawSpan::Math { proto } => {
                let expr = parse_expr(id, "formula span", &proto)?;
                Ok(TextSpan::math(expr_to_display(&expr)))
            }
        })
        .collect()
}

fn reject_placeholders(id: &str, field: &str, text: &str) -> Result<(), TheoryCardError> {
    let bytes = text.as_bytes();
    let found = bytes
        .windows(4)
        .any(|window| &window[..3] == b"ARG" && window[3].is_ascii_digit());
    if found {
        return Err(TheoryCardError::new(format!(
            "theory card '{id}': {field} must stay generic without ARGn placeholders"
        )));
    }
    Ok(())
}

/// Compile-time embedded catalog of per-rule "Why?" theory cards.
#[derive(Clone, Debug, Default)]
pub struct TheoryCatalog {
    pub(crate) cards: BTreeMap<String, TheoryCard>,
}

impl TheoryCatalog {
    /// Returns the embedded built-in theory-card catalog.
    #[must_use]
    pub fn builtin() -> &'static TheoryCatalog {
        BUILTIN_CARDS.get_or_init(|| {
            let base = Self::from_json_sources(&[CARDS_JSON, KERNEL_CARDS_JSON]);
            let school = Self::from_json_sources(&school_sources!("theory_cards"));
            let (Ok(mut catalog), Ok(variants)) = (base, school) else {
                return Self::default();
            };
            catalog.cards.extend(variants.cards);
            catalog
        })
    }

    /// Parses and merges multiple JSON theory-card objects, rejecting duplicate keys.
    ///
    /// # Errors
    ///
    /// Returns [`TheoryCardError`] on duplicate keys, malformed JSON, or invalid cards.
    pub fn from_json_sources(sources: &[&str]) -> Result<Self, TheoryCardError> {
        let mut cards = BTreeMap::new();
        for raw in sources {
            let chunk = Self::from_json(raw)?;
            for (id, card) in chunk.cards {
                if cards.insert(id.clone(), card).is_some() {
                    return Err(TheoryCardError::new(format!("duplicate card '{id}'")));
                }
            }
        }
        Ok(Self { cards })
    }

    /// Parses and validates a theory-card JSON object.
    ///
    /// # Errors
    ///
    /// Returns [`TheoryCardError`] on duplicate keys, bad JSON, empty prose,
    /// malformed examples, or `ARGn` placeholders.
    pub fn from_json(raw: &str) -> Result<Self, TheoryCardError> {
        if let Some(key) = duplicate_top_key(raw) {
            return Err(TheoryCardError::new(format!("duplicate card '{key}'")));
        }
        let parsed: BTreeMap<String, RawCard> = serde_json::from_str(raw)
            .map_err(|detail| TheoryCardError::new(format!("invalid JSON: {detail}")))?;
        let mut cards = BTreeMap::new();
        for (id, raw_card) in parsed {
            cards.insert(id.clone(), raw_card.into_card(&id)?);
        }
        Ok(Self { cards })
    }

    /// Looks up one theory card by rule id.
    #[must_use]
    pub fn get(&self, rule_id: &str) -> Option<&TheoryCard> {
        self.cards.get(rule_id)
    }

    /// Number of loaded theory cards.
    #[must_use]
    pub fn len(&self) -> usize {
        self.cards.len()
    }

    /// Returns `true` when no theory cards are loaded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.cards.is_empty()
    }

    /// Deterministic ordered iterator over `(rule_id, card)` entries.
    pub fn iter(&self) -> impl Iterator<Item = (&String, &TheoryCard)> {
        self.cards.iter()
    }
}
