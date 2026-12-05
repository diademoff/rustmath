//! Theory ("Why?") cards: schema, compile-time loader, and lookup catalog.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::sync::OnceLock;

use math_core::rules::RuleRegistry;
use serde::{Deserialize, Serialize};

pub use crate::theory_audit::audit_theory_cards;
use crate::theory_audit::{explanation_arities, formula_refs_error};

const CARDS_JSON: &str = include_str!("../data/theory_cards.json");
static BUILTIN_CARDS: OnceLock<TheoryCatalog> = OnceLock::new();

/// Keyboard-protocol before/after micro-example attached to a theory card.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryExample {
    pub before: String,
    pub after: String,
}

/// Verified didactic theory card attached to one built-in rule.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryCard {
    pub rule_id: String,
    pub formula: String,
    pub text_en: String,
    pub text_ru: String,
    pub example_before: String,
    pub example_after: String,
}

/// Strict validation or deserialization error for a theory-card catalog.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryCardError {
    pub message: String,
}

impl TheoryCardError {
    fn new(message: String) -> Self {
        Self { message }
    }
}

#[derive(Deserialize)]
struct RawText {
    en: String,
    ru: String,
}

#[derive(Deserialize)]
struct RawExample {
    before: String,
    after: String,
}

#[derive(Deserialize)]
struct RawCard {
    formula: String,
    text: RawText,
    example: RawExample,
}

impl RawCard {
    fn into_card(self, id: &str) -> Result<TheoryCard, TheoryCardError> {
        for (locale, text) in [("English", &self.text.en), ("Russian", &self.text.ru)] {
            if text.trim().is_empty() {
                return Err(TheoryCardError::new(format!(
                    "theory card '{id}': empty {locale} prose"
                )));
            }
        }
        let RawCard {
            formula,
            text: RawText {
                en: text_en,
                ru: text_ru,
            },
            example:
                RawExample {
                    before: example_before,
                    after: example_after,
                },
        } = self;
        Ok(TheoryCard {
            rule_id: id.to_owned(),
            formula,
            text_en,
            text_ru,
            example_before,
            example_after,
        })
    }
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
        BUILTIN_CARDS.get_or_init(|| Self::from_json(CARDS_JSON).unwrap_or_default())
    }

    /// Parses and validates a theory-card JSON object.
    ///
    /// # Errors
    ///
    /// Returns [`TheoryCardError`] on duplicate keys, bad JSON, empty
    /// prose, or out-of-range `ARGn` placeholders.
    pub fn from_json(raw: &str) -> Result<Self, TheoryCardError> {
        if let Some(key) = duplicate_top_key(raw) {
            return Err(TheoryCardError::new(format!("duplicate card '{key}'")));
        }
        let parsed: BTreeMap<String, RawCard> = serde_json::from_str(raw)
            .map_err(|detail| TheoryCardError::new(format!("invalid JSON: {detail}")))?;
        let registry = RuleRegistry::builtin()
            .map_err(|detail| TheoryCardError::new(format!("registry failed: {detail}")))?;
        let arities = explanation_arities().map_err(TheoryCardError::new)?;
        let mut cards = BTreeMap::new();
        for (id, raw_card) in parsed {
            let card = raw_card.into_card(&id)?;
            if let Some(rule) = registry.get(&id)
                && let Some(arity) = arities.get(rule.spec().explain_key.as_str())
                && let Some(detail) = formula_refs_error(&id, &card.formula, *arity)
            {
                return Err(TheoryCardError::new(detail));
            }
            cards.insert(id, card);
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

fn duplicate_top_key(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let (mut depth, mut index, mut seen) = (0usize, 0usize, Vec::new());
    while index < bytes.len() {
        if bytes[index] != b'"' {
            if bytes[index] == b'{' {
                depth += 1;
            } else if bytes[index] == b'}' {
                depth = depth.saturating_sub(1);
            }
            index += 1;
            continue;
        }
        let mut end = index + 1;
        while end < bytes.len() && bytes[end] != b'"' {
            end += usize::from(bytes[end] == b'\\') + 1;
        }
        let mut next = end + 1;
        while next < bytes.len() && bytes[next].is_ascii_whitespace() {
            next += 1;
        }
        if end < bytes.len() && depth == 1 && next < bytes.len() && bytes[next] == b':' {
            let key = &raw[index + 1..end.min(raw.len())];
            if seen.contains(&key) {
                return Some(key.to_owned());
            }
            seen.push(key);
        }
        index = end + 1;
    }
    None
}
