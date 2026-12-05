//! Compile-time embedded RU/EN explanation catalog.

use std::collections::BTreeMap;
use std::sync::OnceLock;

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
        let mut text = template.clone();
        for index in (1..=self.arity).rev() {
            if let Some(value) = args.get(index - 1) {
                text = text.replace(&format!("ARG{index}"), &value.to_string());
            }
        }
        text
    }
}
