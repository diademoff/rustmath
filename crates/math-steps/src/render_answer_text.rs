//! Plain-text answer rendering for matrices, labelled systems, and full answers.
//!
//! `Expr::Display` keeps the protocol form pinned by `display_corpus.json`;
//! answer summaries instead use human-readable bracket notation.

#![forbid(unsafe_code)]

use math_core::display_ast::sort_roots_for_display;
use math_core::{Answer, Confidence, DivergenceKind, Expr};

use crate::card::Locale;
use crate::catalog::Catalog;
use crate::render_labels::Label;

/// Renders matrices as `[[a, b], [c, d]]` and ordered tuples as `(x, y)`.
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
        Expr::System(items) => format!("system({})", answer_list(items, mixed)),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "tuple_expr" && args.len() >= 2 => {
            format!("({})", answer_list(args, mixed))
        }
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

fn answer_list(items: &[Expr], mixed: bool) -> String {
    items
        .iter()
        .map(|item| answer_expr_text(item, mixed))
        .collect::<Vec<_>>()
        .join(", ")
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
                let suffix = if root.multiplicity > 1 {
                    format!(
                        " ({} {})",
                        Label::MULTIPLICITY.get(locale),
                        root.multiplicity
                    )
                } else {
                    String::new()
                };
                format!("{}{suffix}", answer_expr_text(&root.expr, mixed))
            })
            .collect::<Vec<_>>()
            .join(", "),
        Answer::NoSolution { base_set } => match base_set {
            math_core::ast::BaseSet::Complex => Label::NO_COMPLEX.get(locale).to_owned(),
            _ => Label::NO_REAL.get(locale).to_owned(),
        },
        Answer::PeriodicSet { var, families, .. } => {
            crate::render_periodic::family_text(var, families, locale)
        }
        Answer::PeriodicIntervalSet { var, intervals } => {
            crate::render_periodic::interval_text(var, intervals)
        }
        Answer::Identity(_) => Label::IDENTITY.get(locale).to_owned(),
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
            crate::render_tuples::tuple_text(vars, tuples, locale, mixed)
        }
        Answer::Conditional { branches } => render_conditional(branches, catalog, locale, mixed),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => render_divergence(*kind, locale),
        other => crate::render_m4::render_answer_m4(other, catalog, locale, confidence)
            .unwrap_or_else(|| Label::UNSUPPORTED.get(locale).to_owned()),
    }
}

pub(crate) fn render_divergence(kind: DivergenceKind, locale: Locale) -> String {
    match kind {
        DivergenceKind::PosInfinity => "+∞".to_owned(),
        DivergenceKind::NegInfinity => "-∞".to_owned(),
        DivergenceKind::DoesNotExist => Label::DOES_NOT_EXIST.get(locale).to_owned(),
        _ => Label::TITLE_DIVERGES.get(locale).to_owned(),
    }
}

fn render_conditional(
    branches: &[math_core::ConditionalBranch],
    catalog: &Catalog,
    locale: Locale,
    mixed: bool,
) -> String {
    let when = Label::IF.get(locale).trim_end();
    let otherwise = Label::OTHERWISE.get(locale);
    let conj = Label::AND.get(locale);
    branches
        .iter()
        .map(|branch| {
            let answer =
                render_answer_text(&branch.answer, catalog, locale, branch.confidence, mixed);
            if branch.condition.is_empty() {
                format!("{otherwise}: {answer}")
            } else {
                let cond = branch
                    .condition
                    .guards()
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(conj);
                format!("{when} {cond}: {answer}")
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
