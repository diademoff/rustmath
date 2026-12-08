//! Rendering of nonlinear-system solution tuples.

use std::collections::BTreeMap;

use math_core::display_ast::{DisplayOpts, expr_to_display_with_opts};
use math_core::{Expr, RelOp, SymbolId};

use crate::card::TextSpan;
use crate::render_answer_text::answer_expr_text;

/// Renders ordered tuples as `(x = 3, y = 4), (x = 4, y = 3)`.
pub(crate) fn tuple_text(
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    mixed: bool,
) -> String {
    tuples
        .iter()
        .map(|tuple| {
            let entries = vars
                .iter()
                .filter_map(|var| {
                    tuple
                        .get(var)
                        .map(|value| format!("{var} = {}", answer_expr_text(value, mixed)))
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("({entries})")
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Renders ordered tuples as mixed prose/mathematics spans.
pub(crate) fn tuple_spans(
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    mixed: bool,
) -> Vec<TextSpan> {
    let opts = DisplayOpts {
        mixed_answers: mixed,
        ..DisplayOpts::default()
    };
    let mut spans = Vec::new();
    for (index, tuple) in tuples.iter().enumerate() {
        if index > 0 {
            spans.push(TextSpan::text(", "));
        }
        spans.push(TextSpan::text("("));
        for (position, var) in vars.iter().enumerate() {
            let Some(value) = tuple.get(var) else {
                continue;
            };
            if position > 0 {
                spans.push(TextSpan::text(", "));
            }
            let equation = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), value.clone());
            spans.push(TextSpan::math(expr_to_display_with_opts(&equation, opts)));
        }
        spans.push(TextSpan::text(")"));
    }
    spans
}
