//! Plain-text answer rendering for matrices.
//!
//! `Expr::Display` keeps the protocol form pinned by `display_corpus.json`;
//! answer summaries instead use human-readable bracket notation.

#![forbid(unsafe_code)]

use math_core::Expr;

/// Renders one expression, formatting matrices as `[[a, b], [c, d]]`.
pub(crate) fn answer_expr_text(expr: &Expr) -> String {
    let Expr::Matrix(rows) = expr else {
        return expr.to_string();
    };
    let body: Vec<String> = rows
        .iter()
        .map(|cells| {
            cells
                .iter()
                .map(answer_expr_text)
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
