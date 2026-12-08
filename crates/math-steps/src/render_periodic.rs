//! Periodic trigonometric answer rendering for sets and interval families.

#![forbid(unsafe_code)]

use math_core::display_ast::expr_to_display;
use math_core::{Expr, PeriodicFamily, PeriodicInterval, SymbolId};

use crate::card::{Locale, TextSpan};
use crate::render_spans::localized;

fn point(base: &Expr, period: &Expr, param: &SymbolId) -> Expr {
    Expr::add(vec![
        base.clone(),
        Expr::mul(vec![period.clone(), Expr::Symbol(param.clone())]),
    ])
}

/// Renders a periodic solution set as display spans.
pub(crate) fn family_spans(
    var: &SymbolId,
    families: &[PeriodicFamily],
    locale: Locale,
) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (index, family) in families.iter().enumerate() {
        if index > 0 {
            let separator = localized(locale, " or ", " или ");
            spans.push(TextSpan::text(separator));
        }
        spans.push(TextSpan::text(format!("{var} = ")));
        let value = point(&family.base, &family.period, &family.param);
        spans.push(TextSpan::math(expr_to_display(&value)));
    }
    if let Some(family) = families.first() {
        spans.push(TextSpan::text(format!(", {} ∈ ℤ", family.param)));
    }
    spans
}

/// Renders a periodic solution set as plain text.
pub(crate) fn family_text(var: &SymbolId, families: &[PeriodicFamily], locale: Locale) -> String {
    let separator = localized(locale, " or ", " или ");
    let joined = families
        .iter()
        .map(|family| {
            let value = point(&family.base, &family.period, &family.param);
            format!("{var} = {value}")
        })
        .collect::<Vec<_>>()
        .join(&separator);
    match families.first() {
        Some(family) => format!("{joined}, {} ∈ ℤ", family.param),
        None => joined,
    }
}

/// Renders a periodic inequality set as display spans.
pub(crate) fn interval_spans(var: &SymbolId, intervals: &[PeriodicInterval]) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (index, interval) in intervals.iter().enumerate() {
        if index > 0 {
            spans.push(TextSpan::text(" ∪ "));
        }
        let left = if interval.lower_closed { "[" } else { "(" };
        let right = if interval.upper_closed { "]" } else { ")" };
        spans.push(TextSpan::text(format!("{var} ∈ {left}")));
        let lower = point(&interval.lower, &interval.period, &interval.param);
        let upper = point(&interval.upper, &interval.period, &interval.param);
        spans.push(TextSpan::math(expr_to_display(&lower)));
        spans.push(TextSpan::text(", "));
        spans.push(TextSpan::math(expr_to_display(&upper)));
        spans.push(TextSpan::text(right));
    }
    if let Some(interval) = intervals.first() {
        spans.push(TextSpan::text(format!(", {} ∈ ℤ", interval.param)));
    }
    spans
}

/// Renders a periodic inequality set as plain text.
pub(crate) fn interval_text(var: &SymbolId, intervals: &[PeriodicInterval]) -> String {
    let joined = intervals
        .iter()
        .map(|interval| {
            let left = if interval.lower_closed { "[" } else { "(" };
            let right = if interval.upper_closed { "]" } else { ")" };
            let lower = point(&interval.lower, &interval.period, &interval.param);
            let upper = point(&interval.upper, &interval.period, &interval.param);
            format!("{left}{lower}, {upper}{right}")
        })
        .collect::<Vec<_>>()
        .join(" ∪ ");
    match intervals.first() {
        Some(interval) => format!("{var} ∈ {joined}, {} ∈ ℤ", interval.param),
        None => format!("{var} ∈ {joined}"),
    }
}
