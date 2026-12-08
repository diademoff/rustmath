//! Plain-text answer rendering for matrices.
//!
//! `Expr::Display` keeps the protocol form pinned by `display_corpus.json`;
//! answer summaries instead use human-readable bracket notation.

#![forbid(unsafe_code)]

use math_core::Expr;

/// Renders one expression, formatting matrices as `[[a, b], [c, d]]`.
pub(crate) fn answer_expr_text(expr: &Expr, mixed: bool) -> String {
    if mixed && let Expr::Rat(value) = expr {
        return mixed_rat_text(value);
    }
    let Expr::Matrix(rows) = expr else {
        return expr.to_string();
    };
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
