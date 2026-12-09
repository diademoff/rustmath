//! Plain-text answer rendering for matrices, labelled systems, and full answers.
//!
//! `Expr::Display` keeps the protocol form pinned by `display_corpus.json`;
//! answer summaries instead use human-readable bracket notation.

#![forbid(unsafe_code)]

use math_core::display_ast::sort_roots_for_display;
use math_core::{Answer, Confidence, DivergenceKind, Expr};

use crate::card::Locale;
use crate::catalog::Catalog;
use crate::render_spans::localized;

/// Renders one expression, formatting matrices as `[[a, b], [c, d]]`.
pub(crate) fn answer_expr_text(expr: &Expr, mixed: bool) -> String {
    if mixed && let Expr::Rat(value) = expr {
        return mixed_rat_text(value);
    }
    match expr {
        Expr::Matrix(rows) => {
            let body: Vec<String> = rows
                .iter()
                .map(|cells| {
                    cells
                        .iter()
                        .map(|cell| answer_expr_text(cell, mixed))
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .collect();
            format!(
                "[{}]",
                body.iter()
                    .map(|row| format!("[{row}]"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        Expr::System(items) => format!(
            "system({})",
            items
                .iter()
                .map(|item| answer_expr_text(item, mixed))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Rel(math_core::RelOp::Eq, left, right) => {
            format!(
                "{} = {}",
                answer_expr_text(left, mixed),
                answer_expr_text(right, mixed)
            )
        }
        _ => expr.to_string(),
    }
}

/// Renders the plain-text final answer.
pub(crate) fn render_answer_text(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
    mixed: bool,
) -> String {
    match answer {
        Answer::Expr(expr) => answer_expr_text(expr, mixed),
        Answer::RootSet { roots, .. } => sort_roots_for_display(roots)
            .iter()
            .map(|root| {
                let suffix = match (root.multiplicity > 1, locale) {
                    (false, _) => String::new(),
                    (true, Locale::En) => format!(" (multiplicity {})", root.multiplicity),
                    (true, Locale::Ru) => format!(" (кратность {})", root.multiplicity),
                };
                format!("{}{suffix}", answer_expr_text(&root.expr, mixed))
            })
            .collect::<Vec<_>>()
            .join(", "),
        Answer::NoSolution { .. } => {
            localized(locale, "No real solution", "Действительных корней нет")
        }
        Answer::PeriodicSet { var, families, .. } => {
            crate::render_periodic::family_text(var, families, locale)
        }
        Answer::PeriodicIntervalSet { var, intervals } => {
            crate::render_periodic::interval_text(var, intervals)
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
        } => crate::render_tuples::render_system_text(assignments, free_vars, locale),
        Answer::SolutionTuples { vars, tuples, .. } => {
            crate::render_tuples::tuple_text(vars, tuples, mixed)
        }
        Answer::Conditional { branches } => render_conditional(branches, catalog, locale, mixed),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => render_divergence(*kind, locale),
        other => crate::render_m4::render_answer_m4(other, catalog, locale, confidence)
            .unwrap_or_else(|| "Unsupported answer".to_owned()),
    }
}

pub(crate) fn render_divergence(kind: DivergenceKind, locale: Locale) -> String {
    match kind {
        DivergenceKind::PosInfinity => "+∞".to_owned(),
        DivergenceKind::NegInfinity => "-∞".to_owned(),
        DivergenceKind::DoesNotExist => localized(locale, "Does not exist", "Не существует"),
        _ => localized(locale, "Diverges", "Расходится"),
    }
}

fn render_conditional(
    branches: &[math_core::ConditionalBranch],
    catalog: &Catalog,
    locale: Locale,
    mixed: bool,
) -> String {
    let (when, otherwise) = match locale {
        Locale::En => ("if", "otherwise"),
        Locale::Ru => ("если", "иначе"),
    };
    branches
        .iter()
        .map(|branch| {
            let answer =
                render_answer_text(&branch.answer, catalog, locale, branch.confidence, mixed);
            if branch.condition.is_empty() {
                format!("{otherwise}: {answer}")
            } else {
                format!("{when} {}: {answer}", branch.condition)
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

/// Formats an improper rational as `whole num/den` when eligible.
fn mixed_rat_text(value: &math_core::num::Rat) -> String {
    let numer = value.numer().abs();
    let denom = value.denom();
    let eligible = denom.to_i64().is_some_and(|den| den > 1) && numer > denom;
    if !eligible {
        return value.to_string();
    }
    let (Ok(whole), Ok(remainder)) = (
        numer.checked_div_euclid(&denom),
        numer.checked_rem_euclid(&denom),
    ) else {
        return value.to_string();
    };
    if remainder.is_zero() {
        return value.to_string();
    }
    let sign = if value.is_negative() { "-" } else { "" };
    format!("{sign}{whole} {remainder}/{denom}")
}
